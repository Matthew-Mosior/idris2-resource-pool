module Priming

import Types
import Utils

import Data.Array
import Data.Array.Mutable
import Data.Fin
import Data.Linear.Ref1
import Data.List
import Data.Nat
import Data.Pool
import Data.SortedSet
import System
import System.Concurrency
import System.Posix.Time
import System.Posix.Timer

private
check : String -> Bool -> IO ()
check msg ok = when (not ok) (die msg)

private
expectRight : Show e => String -> Either e a -> IO a
expectRight _   (Right x) = pure x
expectRight msg (Left e)  = die (msg ++ ": " ++ show e)

private
createTracked : TestStats -> IO TestResource
createTracked stats = do
  rid <- runIO (casupdate1 stats.created (\x => (S x, x)))
  pure (MkTestResource rid)

private
config : TestStats -> Clock Duration -> (maxres : Nat) ->
         (stripes : Nat) -> LTE 1 maxres -> LTE 1 stripes ->
         LTE stripes maxres -> PoolConfig TestResource
config stats ttl maxres stripes pm ps pb =
  MkPoolConfig (createTracked stats)
               (\_ => runIO (casmod1 stats.freed S))
               ttl (maxres ** pm) (stripes ** (ps, pb)) "priming"

private
onePool : TestStats -> Clock Duration ->
          IO (Pool1 World 1 TestResource)
onePool stats ttl = do
  let cfg = config stats ttl 4 1 (LTESucc LTEZero)
              (LTESucc LTEZero) (LTESucc LTEZero)
  expectRight "newPool" !(runIO (newPool 1 cfg))

private
threePool : TestStats -> IO (Pool1 World 3 TestResource)
threePool stats = do
  let cfg = config stats (duration 60 0) 8 3 (LTESucc LTEZero)
              (LTESucc LTEZero)
              (LTESucc (LTESucc (LTESucc LTEZero)))
  expectRight "newPool" !(runIO (newPool 3 cfg))

private
localAt : {n : Nat} -> Pool1 World n a -> Fin n ->
          IO (LocalPool1 World a)
localAt (MkPool1 _ arr) i = runIO (Data.Array.Core.get arr i)

private
snapshot : LocalPool1 World a -> IO (Stripe a)
snapshot (MkLocalPool1 _ (MkStripe1 ref)) = readref ref

private
entryIds : List (Entry TestResource) -> List Nat
entryIds = map (\(MkEntry r _) => r.rid)

private
unique : List Nat -> Bool
unique [] = True
unique (x :: xs) = not (elem x xs) && unique xs

private
assertStripe : Nat -> Nat -> LocalPool1 World TestResource -> IO ()
assertStripe budget cached lp = do
  MkStripe available cache _ _ _ _ <- snapshot lp
  check "incorrect creation budget" (available == budget)
  check "incorrect cache size" (length cache == cached)
  check "duplicate cached resource" (unique (entryIds cache))

private
assertCounts : TestStats -> Nat -> Nat -> IO ()
assertCounts stats created freed = do
  c <- readref stats.created
  f <- readref stats.freed
  check ("unexpected creation count: " ++ show c) (c == created)
  check ("unexpected free count: " ++ show f) (f == freed)

private
prime : {n : Nat} -> Pool1 World n TestResource -> Nat -> IO ()
prime pool expected = do
  count <- expectRight "primePool" !(runIO (primePool pool))
  check "unexpected full priming count" (count == expected)

private
primeN : {n : Nat} -> Pool1 World n TestResource -> Nat -> Nat -> IO ()
primeN pool requested expected = do
  count <- expectRight "primePoolN" !(runIO (primePoolN requested pool))
  check "unexpected partial priming count" (count == expected)

private
clearPool : {n : Nat} -> Pool1 World n TestResource -> IO ()
clearPool pool@(MkPool1 _ arr) =
  expectRight "destroyAllResources" !(runIO (destroyAllResources pool arr))

export
test_prime_pool : IO ()
test_prime_pool = do
  stats <- newTestStats
  pool <- onePool stats (duration 60 0)
  lp <- localAt pool FZ
  assertStripe 4 0 lp
  assertCounts stats 0 0
  prime pool 4
  assertStripe 0 4 lp
  assertCounts stats 4 0
  clearPool pool
  assertCounts stats 4 4

export
test_prime_pool_n : IO ()
test_prime_pool_n = do
  stats <- newTestStats
  pool <- onePool stats (duration 60 0)
  lp <- localAt pool FZ
  primeN pool 2 2
  assertStripe 2 2 lp
  primeN pool 1 1
  assertStripe 1 3 lp
  assertCounts stats 3 0
  clearPool pool

export
test_prime_pool_zero : IO ()
test_prime_pool_zero = do
  stats <- newTestStats
  pool <- onePool stats (duration 60 0)
  lp <- localAt pool FZ
  primeN pool 0 0
  assertStripe 4 0 lp
  assertCounts stats 0 0
  primeN pool 1 1
  before <- snapshot lp
  primeN pool 0 0
  MkStripe _ oldCache _ _ _ _ <- pure before
  MkStripe _ newCache _ _ _ _ <- snapshot lp
  check "zero priming changed cache" (entryIds oldCache == entryIds newCache)
  assertStripe 3 1 lp
  assertCounts stats 1 0
  clearPool pool

export
test_prime_pool_idempotent : IO ()
test_prime_pool_idempotent = do
  stats <- newTestStats
  pool <- onePool stats (duration 60 0)
  lp <- localAt pool FZ
  prime pool 4
  MkStripe _ before _ _ _ _ <- snapshot lp
  prime pool 0
  prime pool 0
  MkStripe _ after _ _ _ _ <- snapshot lp
  check "repriming changed resource identities" (entryIds before == entryIds after)
  assertStripe 0 4 lp
  assertCounts stats 4 0
  clearPool pool

export
test_prime_pool_over_capacity : IO ()
test_prime_pool_over_capacity = do
  stats <- newTestStats
  pool <- onePool stats (duration 60 0)
  primeN pool 100 4
  primeN pool 100 0
  assertStripe 0 4 !(localAt pool FZ)
  assertCounts stats 4 0
  clearPool pool

export
test_prime_pool_distribution : IO ()
test_prime_pool_distribution = do
  stats <- newTestStats
  pool <- threePool stats
  s0 <- localAt pool FZ
  s1 <- localAt pool (FS FZ)
  s2 <- localAt pool (FS (FS FZ))
  primeN pool 3 3
  assertStripe 2 1 s0
  assertStripe 2 1 s1
  assertStripe 1 1 s2
  prime pool 5
  assertStripe 0 3 s0
  assertStripe 0 3 s1
  assertStripe 0 2 s2
  MkStripe _ c0 _ _ _ _ <- snapshot s0
  MkStripe _ c1 _ _ _ _ <- snapshot s1
  MkStripe _ c2 _ _ _ _ <- snapshot s2
  check "duplicate resources across stripes" (unique (entryIds (c0 ++ c1 ++ c2)))
  assertCounts stats 8 0
  clearPool pool

private
idsAt : {n : Nat} -> Pool1 World n TestResource -> Fin n -> IO (List Nat)
idsAt pool i = do
  MkStripe _ cache _ _ _ _ <- snapshot !(localAt pool i)
  pure (entryIds cache)

private
sameIds : List Nat -> List Nat -> Bool
sameIds xs ys = sort xs == sort ys

export
test_prime_pool_locality : IO ()
test_prime_pool_locality = do
  stats <- newTestStats
  pool <- threePool stats
  prime pool 8
  before0 <- idsAt pool FZ
  before1 <- idsAt pool (FS FZ)
  before2 <- idsAt pool (FS (FS FZ))
  for_ (replicate 20 ()) $ \_ => do
    (r, MkLocalPool1 sid stripe) <- expectRight "takeResource"
                                      !(runIO (takeResource pool))
    let expected : List Nat
        expected = case sid of
                     0 => before0
                     1 => before1
                     2 => before2
                     _ => []
    check "resource acquired from wrong stripe" (elem r.rid expected)
    expectRight "putResource" !(runIO (putResource pool (sid, stripe) r))
    check "stripe 0 migrated" (sameIds before0 !(idsAt pool FZ))
    check "stripe 1 migrated" (sameIds before1 !(idsAt pool (FS FZ)))
    check "stripe 2 migrated" (sameIds before2 !(idsAt pool (FS (FS FZ))))
  assertCounts stats 8 0
  assertStripe 0 3 !(localAt pool FZ)
  assertStripe 0 3 !(localAt pool (FS FZ))
  assertStripe 0 2 !(localAt pool (FS (FS FZ)))
  clearPool pool

private
expectJust : String -> Maybe a -> IO a
expectJust _ (Just x) = pure x
expectJust msg Nothing = die msg

export
test_prime_pool_try_take : IO ()
test_prime_pool_try_take = do
  stats <- newTestStats
  pool <- onePool stats (duration 60 0)
  lp <- localAt pool FZ
  prime pool 4
  assertStripe 0 4 lp
  held <- for (replicate 4 ()) $ \_ => do
    result <- expectRight "tryTakeResource" !(runIO (tryTakeResource pool))
    expectJust "primed resource unavailable" result
  check "duplicate checked-out resource" (unique (map (\(r, _) => r.rid) held))
  extra <- expectRight "tryTakeResource exhausted" !(runIO (tryTakeResource pool))
  case extra of
    Just _ => die "acquired beyond capacity"
    Nothing => pure ()
  assertStripe 0 0 lp
  for_ held $ \(r, MkLocalPool1 sid stripe) =>
    expectRight "putResource" !(runIO (putResource pool (sid, stripe) r))
  assertStripe 0 4 lp
  assertCounts stats 4 0
  clearPool pool

export
test_prime_pool_concurrent : IO ()
test_prime_pool_concurrent = do
  stats <- newTestStats
  pool <- onePool stats (duration 60 0)
  gate <- makeSemaphore 0
  results <- newref (the (List (Either (List StripeError) Nat)) [])
  tids <- for (replicate 16 ()) $ \_ => fork $ do
    semaphoreWait gate
    result <- runIO (primePoolN 4 pool)
    runIO (casmod1 results (result ::))
  for_ (replicate 16 ()) $ \_ => semaphorePost gate
  for_ tids $ \tid => threadWait tid
  rs <- readref results
  check "missing worker results" (length rs == 16)
  counts <- traverse (expectRight "concurrent primePoolN") rs
  check "concurrent reservation count" (sum counts == 4)
  assertStripe 0 4 !(localAt pool FZ)
  assertCounts stats 4 0
  clearPool pool

-- This is a recovery-transition test, not an actual IO exception test.
-- Simulate a failed creation after its capacity reservation has committed.
export
test_prime_pool_creation_failure : IO ()
test_prime_pool_creation_failure = do
  stats <- newTestStats
  pool <- onePool stats (duration 60 0)
  lp@(MkLocalPool1 sid stripe@(MkStripe1 ref)) <- localAt pool FZ
  runIO (casmod1 ref (\(MkStripe a c q qr i cancelled) =>
                       MkStripe (pred a) c q qr i cancelled))
  assertStripe 3 0 lp
  expectRight "restoreSize" !(runIO (restoreSize (sid, stripe)))
  assertStripe 4 0 lp
  assertCounts stats 0 0
  prime pool 4
  assertStripe 0 4 lp
  assertCounts stats 4 0
  clearPool pool

private
expectDelivered : Maybe (WakeResult TestResource) -> IO TestResource
expectDelivered (Just (Deliver resource)) = pure resource
expectDelivered _ = die "live waiter did not receive primed resource"

-- Synthetic stripe fixture: a live waiter and a free creation slot coexist.
-- Normally correct acquisition/restore transitions prevent this state.
private
handoff : Bool -> IO ()
handoff cancelFirst = do
  stats <- newTestStats
  pool <- onePool stats (duration 60 0)
  lp@(MkLocalPool1 sid stripe@(MkStripe1 ref)) <- localAt pool FZ
  dead <- the (IO (Channel (WakeResult TestResource))) makeChannel
  live <- the (IO (Channel (WakeResult TestResource))) makeChannel
  let queue : Queue (Waiter TestResource)
      queue = if cancelFirst
                 then QNode (MkWaiter 0 dead) (QNode (MkWaiter 1 live) QEnd)
                 else QNode (MkWaiter 1 live) QEnd
  let cancelled : SortedSet Nat
      cancelled = if cancelFirst then insert 0 empty else empty
  runIO (casmod1 ref (\(MkStripe a c _ _ _ _) =>
                       MkStripe a c queue QEnd 2 cancelled))
  done <- the (IO (Channel (Either (List StripeError) Nat))) makeChannel
  tid <- fork $ do
    result <- runIO (primePoolN 1 pool)
    channelPut done result
  wake <- channelGetWithTimeout live 5000
  r <- expectDelivered wake
  result <- expectJust "priming worker timed out" !(channelGetWithTimeout done 5000)
  count <- expectRight "primePoolN handoff" result
  threadWait tid
  check "unexpected handoff count" (count == 1)
  check "wrong delivered resource" (r.rid == 0)
  MkStripe _ _ q qr _ tombstones <- snapshot lp
  case (q, qr) of
    (QEnd, QEnd) => pure ()
    _ => die "waiter not removed from queue"
  check "cancelled tombstone not removed" (not (contains 0 tombstones))
  assertStripe 3 0 lp
  assertCounts stats 1 0
  expectRight "return delivered resource" !(runIO (putResource pool (sid, stripe) r))
  assertStripe 3 1 lp
  clearPool pool

export
test_prime_pool_waiter_handoff : IO ()
test_prime_pool_waiter_handoff = handoff False

export
test_prime_pool_cancelled_waiter : IO ()
test_prime_pool_cancelled_waiter = handoff True

export
test_prime_pool_after_cleanup : IO ()
test_prime_pool_after_cleanup = do
  stats <- newTestStats
  pool <- onePool stats (duration 0 100000)
  lp <- localAt pool FZ
  prime pool 4
  assertStripe 0 4 lp
  usleep 300000
  -- tryTakeResource runs opportunistic cleanup without creating a resource.
  result <- expectRight "trigger TTL cleanup" !(runIO (tryTakeResource pool))
  case result of
    Just _ => die "expired resource was acquired"
    Nothing => pure ()
  assertStripe 4 0 lp
  assertCounts stats 4 4
  prime pool 4
  assertStripe 0 4 lp
  assertCounts stats 8 4
  MkStripe _ cache _ _ _ _ <- snapshot lp
  check "expired resource reused" (all (\i => i >= 4) (entryIds cache))
  clearPool pool
  assertCounts stats 8 8

export
test_prime_pool_after_destroy : IO ()
test_prime_pool_after_destroy = do
  stats <- newTestStats
  pool@(MkPool1 cfg _) <- onePool stats (duration 60 0)
  lp <- localAt pool FZ
  prime pool 4
  (r, MkLocalPool1 sid stripe) <- expectRight "takeResource"
                                    !(runIO (takeResource pool))
  -- Current main's destroyResource only handles the capacity transition.
  -- The caller must free the checked-out resource before restoring capacity.
  freeresource cfg r
  expectRight "destroyResource" !(runIO (destroyResource (sid, stripe)))
  assertStripe 1 3 lp
  assertCounts stats 4 1
  prime pool 1
  assertStripe 0 4 lp
  assertCounts stats 5 1
  MkStripe _ cache _ _ _ _ <- snapshot lp
  check "destroyed resource reused" (not (elem r.rid (entryIds cache)))
  check "replacement missing" (elem 4 (entryIds cache))
  clearPool pool
  assertCounts stats 5 5
  assertStripe 4 0 lp
  prime pool 4
  assertCounts stats 9 5
  assertStripe 0 4 lp
  clearPool pool
  assertCounts stats 9 9

export
test_priming : IO ()
test_priming = do
  test_prime_pool
  test_prime_pool_n
  test_prime_pool_zero
  test_prime_pool_idempotent
  test_prime_pool_over_capacity
  test_prime_pool_distribution
  test_prime_pool_locality
  test_prime_pool_try_take
  test_prime_pool_concurrent
  test_prime_pool_creation_failure
  test_prime_pool_waiter_handoff
  test_prime_pool_cancelled_waiter
  test_prime_pool_after_cleanup
  test_prime_pool_after_destroy
