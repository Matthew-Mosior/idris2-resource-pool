||| Resource Pool
module Data.Pool

import public Data.Pool.Internal

import Control.Monad.Elin
import Control.Monad.MCancel
import Data.Array
import Data.Array.Mutable
import Data.Either
import Data.Linear.Ref1
import Data.Linear.Traverse1
import Data.List
import Data.SortedSet
import System.Concurrency
import System.Info
import System.Posix.Timer
import System.Posix.Timer.Prim
import Syntax.T1

%language ElabReflection

%default total

%hide Data.List.Elem.get

--------------------------------------------------------------------------------
--          Utilities
--------------------------------------------------------------------------------

||| Grab CLOCK_MONOTONIC.
|||
grabMonotonicTime : Elin World [Errno] (IClock CLOCK_MONOTONIC)
grabMonotonicTime = getTime CLOCK_MONOTONIC

||| Grab CLOCK_REALTIME.
|||
grabRealTime : Elin World [Errno] (IClock CLOCK_REALTIME)
grabRealTime = getTime CLOCK_REALTIME

||| Cancellation check.
|||
isCancelled :  Nat
            -> Queue Nat
            -> Bool
isCancelled _ QEnd         =
  False
isCancelled x (QNode y ys) =
  let True = x == y
        | False =>
            isCancelled x ys
    in True

||| Append a value into the `Queue a`.
|||
appendQ :  Queue a
        -> a
        -> Queue a
appendQ QEnd         x =
  QNode x QEnd
appendQ (QNode y ys) x =
  QNode y (appendQ ys x)

||| Reverse a `Queue a`.
|||
reverseQ :  Queue a
         -> Queue a
reverseQ q =
  go q QEnd
  where
    go :  Queue a
       -> Queue a
       -> Queue a
    go QEnd         acc =
      acc
    go (QNode x xs) acc =
      go xs (QNode x acc)

||| Append two `Queue a`.
|||
appendAll :  Queue a
          -> Queue a
          -> Queue a
appendAll QEnd         ys =
  ys
appendAll (QNode x xs) ys =
  QNode x (appendAll xs ys)

||| Normalize two `Queue Waiter`s.
|||
normalize :  Queue (Waiter a)
          -> Queue (Waiter a)
          -> Queue (Waiter a)
normalize QEnd q2 =
  q2
normalize q1   q2 =
  appendAll q1 q2

||| Dequeue first live waiter.
|||
dequeueLive :  Queue (Waiter a)
            -> SortedSet Nat
            -> (Maybe (Waiter a), Queue (Waiter a), SortedSet Nat)
dequeueLive QEnd                              cancelled =
  (Nothing, QEnd, cancelled)
dequeueLive (QNode w@(MkWaiter id wake) rest) cancelled =
  let True = contains id cancelled
        | False =>
            -- live waiter
            (Just w, rest, cancelled)
    in -- cancelled waiter
       -- consume tombstone and continue
       dequeueLive rest (delete id cancelled)

||| Stripe-level dequeue.
|||
dequeueStripe :  Stripe a
              -> (Maybe (Waiter a), Stripe a)
dequeueStripe (MkStripe available cache queue queuer nextid cancelled) =
  let fullq                  = normalize queue queuer
      (mw, rest, cancelled') = dequeueLive fullq cancelled
      Just w                 = mw
        | Nothing =>
           (Nothing, MkStripe available cache QEnd QEnd nextid cancelled')
    in (Just w, MkStripe available cache rest QEnd nextid cancelled')

||| Check to see if entry is stale.
|||
isStale :  Clock Duration
        -> IClock CLOCK_MONOTONIC
        -> Entry a
        -> Bool
isStale ttl now (MkEntry _ lastused) =
  timeDifference now lastused > ttl

||| Release one unit of resource creation capacity.
|||
||| Behavior:
||| - If a live waiter exists, transfer the creation slot
|||   directly to that waiter via `Create`.
||| - Otherwise, increment the available creation capacity.
||| - Cancelled waiters are skipped and their tombstones
|||   are removed.
|||
||| Concurrency:
||| - Waiter selection and capacity accounting occur in a
|||   single CAS transition.
||| - Wake effects are executed only after successful CAS.
||| - No IO occurs during CAS evaluation.
|||
||| Notes:
||| - This function deliberately does not use `casWithEffects`
|||   to avoid mutual recursion with `runEffects`.
||| - The caller must own a creation slot being released.
|||
private
releaseCapacity :  Stripe1 World a
                -> F1' World
releaseCapacity (MkStripe1 striperef) t =
  let wake # t := casupdate1 striperef step t
    in case wake of
         Nothing =>
           () # t
         Just ch =>
           ioToF1 (channelPut ch Create) t
  where
    step :  Stripe a
         -> (Stripe a, Maybe (Channel (WakeResult a)))
    step stripe =
      let (mw, MkStripe available cache queue queuer nextid cancelled) =
            dequeueStripe stripe
        in case mw of
             Nothing =>
               ( MkStripe (S available)
                          cache
                          queue
                          queuer
                          nextid
                          cancelled
               , Nothing
               )
             Just (MkWaiter _ wake) =>
               ( MkStripe available
                          cache
                          queue
                          queuer
                          nextid
                          cancelled
               , Just wake
               )

||| Execute `Stripe a` effects after CAS commit.
|||
||| This is the only place IO is performed for Stripe transitions.
|||
||| Guarantees:
||| - Effects are executed exactly once (only after successful CAS).
||| - Ordering is preserved.
||| - No effects are run on CAS retry.
|||
export
runEffects :  (Nat, Stripe1 World a)
           -> List (StripeEffect a)
           -> F1 World (Either (List StripeError) ())
runEffects (stripeid, (MkStripe1 striperef)) effects t =
  let effects' # t := traverse1 (runEffect (stripeid, (MkStripe1 striperef))) effects t
      effectserrs  := concat $ lefts effects'
    in case effectserrs of
         []           =>
           Right () # t
         effectserrs' =>
           Left effectserrs' # t
  where
    ||| Free a resource and release its creation capacity.
    |||
    ||| Capacity is released only after the resource's
    ||| destruction callback completes.
    |||
    freeAndRelease :  Stripe1 World a
                   -> (a -> IO ())
                   -> a
                   -> F1' World
    freeAndRelease stripe free val t =
      let () # t := ioToF1 (free val) t
        in releaseCapacity stripe t
    runEffect :  (Nat, Stripe1 World a)
              -> StripeEffect a
              -> F1 World (Either (List StripeError) ())
    runEffect _                                 None                      t =
      Right () # t
    runEffect _                                 (Wake ch val)             t =
      let () # t := ioToF1 (channelPut ch val) t
        in Right () # t
    runEffect _                                 (WakeMany pairs)          t =
      let () # t := traverse1_ (\(ch,val) => ioToF1 (channelPut ch val)) pairs t
        in Right () # t
    runEffect (_, stripe)                       (FreeMany free xs)        t =
      let () # t := traverse1_ (freeAndRelease stripe free) xs t
        in Right () # t
    runEffect (stripeid, (MkStripe1 striperef)) (InsertWithTimestamp val) t =
      let monotonicnow # t := ioToF1 (runElinIO grabMonotonicTime) t
        in case monotonicnow of
             Left monotonicnowerr =>
               let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                   Right realtimenow' := realtimenow
                     | Left realtimenowerr =>
                         Left [ MkStripeError stripeid "Data.Pool.runEffects.runEffect" (show monotonicnowerr) Nothing
                              , MkStripeError stripeid "Data.Pool.runEffects.runEffect" (show realtimenowerr) Nothing
                              ] # t
                 in Left [MkStripeError stripeid "Data.Pool.runEffects.runEffect" (show monotonicnowerr) (Just realtimenow')] # t
             Right monotonicnow'  =>
               let entry  := MkEntry val monotonicnow'
                   () # t := casupdate1 striperef (\(MkStripe available cache queue queuer nextid cancelled) =>
                                                     (MkStripe available (entry :: cache) queue queuer nextid cancelled, ())
                                                  ) t
                 in Right () # t

||| Atomically apply a `Stripe a` transition and execute its effects.
|||
||| This is the central concurrency primitive of the `Stripe a` model.
|||
||| Behavior:
||| - Applies a pure state transition (`Stripe -> StripeStep`) under CAS.
||| - Retries automatically on contention using `casupdate1`.
||| - Extracts effects only from the successful committed transition.
||| - Executes effects exactly once after CAS succeeds.
|||
||| Guarantees:
||| - Linearizability, such that the `Stripe a` transition appears atomic.
||| - No duplicated effects (retries do not leak effects).
||| - No IO occurs during CAS evaluation.
||| - Effects are executed strictly after commit.
|||
||| Design Notes:
||| - `stepfn` must be pure (no IO, no external mutation).
||| - All side effects must be encoded in `StripeEffect a`.
||| - This function is the only place where `Stripe a` transitions are committed.
|||
export
casWithEffects :  (Nat, Stripe1 World a)
               -> (Stripe a -> StripeStep a)
               -> F1 World (Either (List StripeError) ())
casWithEffects (stripeid, (MkStripe1 striperef)) stepfn t =
  let effects # t := casupdate1 striperef (\stripe =>
                                            let (MkStripeStep stripe' stripeeffects) = stepfn stripe
                                              in (stripe', stripeeffects)
                                          ) t
    in runEffects (stripeid, (MkStripe1 striperef)) effects t

--------------------------------------------------------------------------------
--          Configuration
--------------------------------------------------------------------------------

||| Set the number of stripes in the `PoolConfig a`.
export
setNumStripes :  (pc : PoolConfig a)
              -> (n ** (LTE 1 n, LTE n (fst (poolmaxresources pc))))
              -> PoolConfig a
setNumStripes (MkPoolConfig create free cachettl (maxres ** prfmaxres) _ pclabel) numstripes =
  MkPoolConfig create
               free
               cachettl
               (maxres ** prfmaxres)
               numstripes
               pclabel

||| Assign a label to the `PoolConfig a`.
export
setPoolLabel :  String
             -> PoolConfig a
             -> PoolConfig a
setPoolLabel label pc =
  { poolconfiglabel := label } pc

||| Construct a timestamped StripeError.
|||
||| If CLOCK_REALTIME cannot be retrieved, retain both
||| the original error and the clock retrieval error.
|||
private
mkStripeErrors :  Nat
               -> String
               -> String
               -> F1 World (List StripeError)
mkStripeErrors stripeid fnname err t =
  let realtimenow # t := ioToF1 (runElinIO grabRealTime) t
    in case realtimenow of
         Left clockerr =>
           [ MkStripeError stripeid fnname (show clockerr) Nothing
           , MkStripeError stripeid fnname err Nothing
           ] # t
         Right now     =>
           [MkStripeError stripeid fnname err (Just now)] # t

--------------------------------------------------------------------------------
--          Resource Management
--------------------------------------------------------------------------------

||| Deliver a value to a `Stripe a` state.
|||
||| This function:
||| - Updates Stripe state
||| - Emits wake effects
|||
||| Invariants:
||| - Each wake corresponds to a committed state transition.
||| - Queue ordering is preserved.
||| - No side effects occur during evaluation.
|||
export
signal :  Stripe a
       -> WakeResult a
       -> StripeStep a
signal stripe result =
  let (mw, MkStripe available cache queue queuer nextid cancelled) =
        dequeueStripe stripe
    in case mw of
         Nothing =>
           case result of
             Deliver val =>
               MkStripeStep
                 (MkStripe available
                           cache
                           queue
                           queuer
                           nextid
                           cancelled)
                 [InsertWithTimestamp val]
             Create =>
               MkStripeStep
                 (MkStripe (S available)
                           cache
                           queue
                           queuer
                           nextid
                           cancelled)
                 [None]
             Cancelled =>
               MkStripeStep
                 (MkStripe available
                           cache
                           queue
                           queuer
                           nextid
                           cancelled)
                 [None]
         Just (MkWaiter _ wake) =>
           MkStripeStep
             (MkStripe available
                       cache
                       queue
                       queuer
                       nextid
                       cancelled)
             [Wake wake result]

||| Restore one unit of available capacity in the `Stripe a`.
|||
||| Behavior:
||| - Increments `available` by 1.
||| - Does not modify cache or queue.
||| - Emits no effects.
|||
||| Used when resource creation fails after capacity was reserved.
|||
||| Guarantees:
||| - Atomic under CAS.
||| - No IO performed.
||| - Safe under contention.
|||
||| Restore or transfer one unit of resource creation capacity.
|||
||| If a live waiter exists, transfer the reserved capacity
||| directly to that waiter.
|||
||| Otherwise, restore the capacity to the Stripe.
||| Restore one unit of resource creation capacity.
|||
||| Behavior:
||| - If a live waiter exists, transfer the creation slot
|||   directly to that waiter via `Create`.
||| - Otherwise, increment the available creation capacity.
|||
||| Used when resource creation fails after capacity was
||| reserved or when an existing resource is destroyed.
|||
||| Guarantees:
||| - Atomic capacity accounting under CAS.
||| - Cancelled waiters are skipped.
||| - Wake effects execute only after successful CAS.
|||
export
restoreSize :  (Nat, Stripe1 World a)
            -> F1 World (Either (List StripeError) ())
restoreSize (_, stripe) t =
  let () # t := releaseCapacity stripe t
    in Right () # t

||| Create a resource using previously reserved capacity.
|||
||| Restore the reserved capacity if resource creation aborts.
|||
private
createWithCleanup :  PoolConfig a
                  -> (Nat, Stripe1 World a)
                  -> Elin World [Errno] a
createWithCleanup (MkPoolConfig createResource _ _ _ _ _) stripe =
  onAbort (liftIO createResource)
          (do _ <- runIO (restoreSize stripe)
              liftIO (pure ())
          )

||| Create a new striped resource pool.
|||
||| Behavior:
||| - Allocates exactly `mstripes` independent `Stripe`s.
||| - Distributes the total capacity (`poolmaxresources`) across stripes as evenly as possible:
|||  - Each stripe receives either `base` or `base + 1` capacity.
|||  - The first `rest` stripes receive the extra unit.
||| - Initializes each stripe with:
|||  - `available = assigned capacity`
|||  - empty cache
|||  - empty waiter queues
|||  - fresh waiter id supply
||| - Constructs a `LocalPool1` for each stripe and stores them in a mutable array.
|||
||| Resource Distribution:
||| - Let:
|||  - `base = div maxres mstripes`
|||  - `rest = mod maxres mstripes`
||| - Then:
|||  - Total capacity is preserved: sum(stripes) = maxres
|||  - Load is balanced with minimal skew (difference ≤ 1).
|||
||| Concurrency Model:
||| - Each stripe is independent and owns its own:
|||   - resource cache
|||   - waiter queues
|||   - capacity accounting
||| - Threads interact with exactly one stripe at a time (via `getLocalPool`).
||| - This minimizes contention and improves scalability.
|||
||| Cleanup Model:
||| - No global collector thread is created.
||| - Resource cleanup is performed opportunistically via `cleanStripeIfNeeded`.
||| - This ensures:
|||   - No background threads.
|||   - Cleanup proportional to usage.
|||   - Deterministic behavior (no GC reliance).
|||
||| Guarantees:
||| - Total capacity never exceeds `poolmaxresources`.
||| - Each stripe starts empty but with full creation capacity.
||| - No IO occurs during stripe initialization except allocation of refs.
||| - Array is fully initialized before being returned.
|||
||| Failure Conditions:
||| - Crashes if:
|||   - An impossible index is encountered during initialization (should be unreachable).
|||   - A `Nat -> Fin` conversion fails (indicates internal inconsistency).
|||
||| Notes:
||| - `numstripes` is explicit, avoiding runtime dependency on capabilities.
||| - The caller is responsible for eventual cleanup via `destroyAllResources`.
||| - This function performs no resource creation; resources are created lazily on demand.
|||
||| Invariants Established:
||| - Each `LocalPool1` corresponds to exactly one stripe.
||| - Stripe state is valid and consistent for CAS-based transitions.
||| - Waiter queues and cancellation queues start empty.
|||
export
newPool :  (numstripes : Nat)
        -> PoolConfig a
        -> F1 World (Either (List Pool1Error) (Pool1 World numstripes a))
newPool numstripes pc@(MkPoolConfig create free cachettl (maxres ** prfmaxres) _ pclabel) t =
  let striperesources := let base = div maxres numstripes
                             rest = mod maxres numstripes
                           in zip (range Z numstripes)
                                  (distribute base rest numstripes)
      pools       # t := unsafeMArray1 numstripes t
      pools'      # t := saturateLocalPools 0 numstripes striperesources pools t
      Right ()        := pools'
        | Left errors =>
            Left errors # t
    in Right (MkPool1 pc pools) # t
  where
    range :  Nat
          -> Nat
          -> List Nat
    range start Z     =
      []
    range start (S k) =
      start :: range (S start) k
    distribute :  Nat
               -> Nat
               -> Nat
               -> List Nat
    distribute base rest Z      =
      []
    distribute base Z     (S k) =
      base :: distribute base Z k
    distribute base (S r) (S k) =
      (S base) :: distribute base r k
    saturateLocalPools :  (o, x : Nat)
                       -> {auto v : Ix x numstripes}
                       -> {auto 0 prf : LTE o $ ixToNat v}
                       -> (resources : List (Nat, Nat))
                       -> (arr : MArray World numstripes (LocalPool1 World a))
                       -> F1 World (Either (List Pool1Error) ())
    saturateLocalPools o Z     _         _   t =
      Right () # t
    saturateLocalPools o (S j) resources arr t =
      case lookup j resources of
        Nothing       =>
          let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
              Right realtimenow' := realtimenow
                | Left realtimenowerr =>
                    let newerrors := [ MkPool1Error "Data.Pool.newPool.saturatePools" (show realtimenowerr) Nothing
                                     , MkPool1Error "Data.Pool.newPool.saturatePools" "impossible index" Nothing
                                     ]
                      in Left newerrors # t
              newerrors := [MkPool1Error "Data.Pool.newPool.saturatePools" "impossible index" (Just realtimenow')]
            in Left newerrors # t
        Just resource =>
          let striperef  # t := ref1 ( MkStripe resource
                                                []
                                                QEnd
                                                QEnd
                                                0
                                                empty
                                     ) t
              striperef1     := MkStripe1 striperef
              localpool      := MkLocalPool1 j striperef1
              Just j'        := tryNatToFin j
                | Nothing =>
                    let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                        Right realtimenow' := realtimenow
                          | Left realtimenowerr =>
                              let newerrors := [ MkPool1Error "Data.Pool.newPool.saturatePools" (show realtimenowerr) Nothing
                                               , MkPool1Error "Data.Pool.newPool.saturatePools" "couldn't convert Nat to Fin" Nothing
                                               ]
                                in Left newerrors # t
                        newerrors := [MkPool1Error "Data.Pool.newPool.saturatePools" "couldn't convert Nat to Fin" (Just realtimenow')]
                      in Left newerrors # t
              ()         # t := set arr j' localpool t
            in saturateLocalPools o j resources arr t

||| Select a `LocalPool1 World a` for the current thread.
|||
||| This function deterministically maps the calling thread to one of the
||| available stripes using a modulo-based hashing scheme.
|||
||| Behavior:
||| - Computes a stripe index `sid`:
|||  - If `n == 1`, always selects index `0` (fast path).
|||  - Otherwise:
|||   - Retrieves the current thread id (`getThreadId`).
|||   - Maps it into `[0, n)` via modulo arithmetic.
||| - Converts the resulting index into a `Fin n`.
||| - Returns the corresponding `LocalPool1` from the array.
|||
||| Thread-to-Stripe Mapping:
||| - Mapping is stable for a given thread id.
||| - Different threads are distributed across stripes.
||| - Collisions are possible but minimized under uniform thread ids.
|||
||| Concurrency Implications:
||| - Each thread interacts primarily with a single stripe.
||| - Reduces contention compared to a single global pool.
||| - Enables scalable parallel access under CAS-based updates.
|||
||| Arithmetic Details:
||| - Uses a custom `remInt` implementation to ensure:
|||  - Correct behavior for negative thread ids (if any).
|||  - Avoidance of undefined behavior from division/modulo edge cases.
||| - Conversion pipeline:
|||  - Int (thread id)
|||   - modulo n
|||   - Nat
|||   - Fin n
|||
||| Guarantees:
||| - Always returns a valid `LocalPool1` when invariants hold.
||| - No mutation of pool state occurs.
||| - No blocking or waiting.
|||
||| Failure Conditions:
||| - Crashes if:
|||   - Conversion from `Nat` to `Fin n` fails (should be impossible if modulo is correct).
|||   - Division by zero is attempted (guarded by invariant `n >= 1`).
|||
||| Performance:
||| - O(1) selection.
||| - Minimal overhead in the `n == 1` case (no IO, no modulo).
||| - Single IO call (`getThreadId`) in the general case.
|||
||| Design Notes:
||| - This function is intentionally simple and deterministic.
||| - It avoids randomness or hashing to keep behavior predictable.
||| - Stripe selection is orthogonal to resource availability:
|||  - Load balancing is achieved probabilistically via thread distribution.
|||
||| Invariants:
||| - `n >= 1` (guaranteed by `PoolConfig` construction).
||| - `pools` contains exactly `n` initialized entries.
||| - Each index in `[0, n)` maps to a valid `LocalPool1`.
|||
||| Relationship to the system:
||| - This is the entry point for all pool operations:
|||  - `takeResource`
|||  - `tryTakeResource`
|||  - `putResource`
||| - It determines which stripe's CAS state machine is used.
|||
private
getLocalPool :  {n : Nat}
             -> Pool1 World n a
             -> F1 World (Either (List Pool1Error) (LocalPool1 World a))
getLocalPool pool@(MkPool1 _ localpools) t =
  case n == 1 of
    True  =>
      let sid         := 0
          sid'        := remInt sid (cast {to=Int} n)
          Just sid''  := sid'
            | Nothing =>
                let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                    Right realtimenow' := realtimenow
                      | Left realtimenowerr =>
                          let newerrors := [ MkPool1Error "Data.Pool.getLocalPool" (show realtimenowerr) Nothing
                                           , MkPool1Error "Data.Pool.getLocalPool" "division by zero" Nothing
                                           ]
                            in Left newerrors # t
                    newerrors := [MkPool1Error "Data.Pool.getLocalPool" "division by zero" (Just realtimenow')]
                  in Left newerrors # t
          Just sid''' := tryNatToFin (cast {to=Nat} sid'')
            | Nothing =>
                let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                    Right realtimenow' := realtimenow
                      | Left realtimenowerr =>
                          let newerrors := [ MkPool1Error "Data.Pool.getLocalPool" (show realtimenowerr) Nothing
                                           , MkPool1Error "Data.Pool.getLocalPool" "couldn't convert Nat to Fin" Nothing
                                           ]
                            in Left newerrors # t
                    newerrors := [MkPool1Error "Data.Pool.getLocalPool" "couldn't convert Nat to Fin" (Just realtimenow')]
                  in Left newerrors # t
          sid'''' # t := get localpools sid''' t
        in Right sid'''' # t
    False =>
      let sid     # t := ioToF1 getThreadId t
          sid'        := remInt sid (cast {to=Int} n)
          Just sid''  := sid'
            | Nothing =>
                let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                    Right realtimenow' := realtimenow
                      | Left realtimenowerr =>
                          let newerrors := [ MkPool1Error "Data.Pool.getLocalPool" (show realtimenowerr) Nothing
                                           , MkPool1Error "Data.Pool.getLocalPool" "division by zero" Nothing
                                           ]
                            in Left newerrors # t
                    newerrors := [MkPool1Error "Data.Pool.getLocalPool" "division by zero" (Just realtimenow')]
                  in Left newerrors # t
          Just sid''' := tryNatToFin (cast {to=Nat} sid'')
            | Nothing =>
                let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                    Right realtimenow' := realtimenow
                      | Left realtimenowerr =>
                          let newerrors := [ MkPool1Error "Data.Pool.getLocalPool" (show realtimenowerr) Nothing
                                           , MkPool1Error "Data.Pool.getLocalPool" "couldn't convert Nat to Fin" Nothing
                                           ]
                            in Left newerrors # t
                    newerrors := [MkPool1Error "Data.Pool.getLocalPool" "couldn't convert Nat to Fin" (Just realtimenow')]
                  in Left newerrors # t
          sid'''' # t := get localpools sid''' t
        in Right sid'''' # t
  where
    signumInt :  Int
              -> Int
    signumInt x =
      let False = x > 0
            | True =>
                1
          False = x < 0
            | True =>
                -1
        in 0 
    quotInt :  Int
            -> Int
            -> Int
    quotInt x y =
      let q     = x `div` y
          r     = x `mod` y
          False = (r /= 0) && (signumInt x /= signumInt y)
            | True =>
                q + 1
        in q
    remInt :  Int
           -> Int
           -> Maybe Int
    remInt x y =
      let False = y == 0
            | True =>
                Nothing
        in Just $ x - (quotInt x y) * y

||| Publish a timestamped resource to a Stripe.
|||
||| If a live waiter exists, transfer the resource directly
||| to that waiter. Otherwise, insert it into the cache.
|||
||| Neither operation modifies the remaining creation budget.
|||
private
publishResource :  Stripe a
                -> Entry a
                -> StripeStep a
publishResource stripe entry@(MkEntry val _) =
  let (mw, MkStripe available cache queue queuer nextid cancelled) =
        dequeueStripe stripe
    in case mw of
         Nothing =>
           MkStripeStep
             (MkStripe available
                       (entry :: cache)
                       queue
                       queuer
                       nextid
                       cancelled)
             [None]
         Just (MkWaiter _ wake) =>
           MkStripeStep
             (MkStripe available
                       cache
                       queue
                       queuer
                       nextid
                       cancelled)
             [Wake wake (Deliver val)]

||| Block until a resource is delivered to this waiter.
|||
||| Behavior:
||| - Waits on the provided `Channel (Maybe a)` for a wakeup signal.
||| - Returns:
|||  - `Just a` if a resource is successfully delivered.
|||  - `Nothing` if the waiter is cancelled or destroyed.
|||
||| Cancellation:
||| - If the waiting thread is aborted, the `cleanup` handler is invoked.
||| - This atomically marks the waiter as cancelled by inserting its `wid` into the Stripe's `cancelled` queue.
||| - Cancellation is lazy, cancelled waiters are skipped during dequeue.
|||
||| Guarantees:
||| - No busy waiting, the thread blocks on a channel.
||| - No lost wakeups, every successful `signal` results in exactly one `channelPut` to a live waiter.
||| - Safe under races:
|||  - If cancellation happens before wake, waiter is skipped later.
|||  -  If wake happens before cancellation, value is delivered.
||| - Exactly-once semantics:
|||  - Each waiter receives at most one wakeup.
|||  - Each wakeup corresponds to a committed Stripe transition.
|||
||| Design Notes:
||| - This function performs no direct Stripe mutation except in `cleanup`.
||| - All coordination with producers happens via `signal` + `StripeEffect`.
||| - The `Channel (Maybe a)` encodes both success (`Just`) and termination (`Nothing`).
|||
||| Invariants:
||| - `wid` must be the same identifier used when enqueuing the waiter.
||| - The channel must be single-consumer and used exactly once.
||| - Stripe state remains the single source of truth for cancellation.
|||
export
waitForResource :  (Nat, Stripe1 World a)
                -> Nat                    -- waiter id
                -> Channel (WakeResult a) -- wake channel
                -> F1 World (Either (List StripeError) (WakeResult a))
waitForResource (stripeid, (MkStripe1 striperef)) wid wake t =
  let res    # t := ioToF1 (runElinIO (waitForResource' (MkStripe1 striperef) wid wake)) t
      Right res' := res
        | Left err =>
            let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                Right realtimenow' := realtimenow
                  | Left realtimenowerr =>
                      let newerrors := [ MkStripeError stripeid "Data.Pool.waitForResource" (show realtimenowerr) Nothing
                                       , MkStripeError stripeid "Data.Pool.waitForResource" (show err) Nothing
                                       ]
                        in Left newerrors # t
                newerrors := [MkStripeError stripeid "Data.Pool.waitForResource" (show err) (Just realtimenow')]
              in Left newerrors # t
    in Right res' # t
  where
    cleanup :   Stripe1 World a
             -> Nat
             -> F1' World
    cleanup (MkStripe1 mstripe) wid t =
      casupdate1 mstripe (\(MkStripe available cache queue queuer nextid cancelled) =>
                           (MkStripe available cache queue queuer nextid (insert wid cancelled), ())
                         ) t
    waitForResource'' :  Channel (WakeResult a)
                      -> F1 World (WakeResult a)
    waitForResource'' wake t =
      ioToF1 (channelGet wake) t
    waitForResource' :  MCancel (Elin World)
                     => Stripe1 World a
                     -> Nat
                     -> Channel (WakeResult a)
                     -> Elin World [Errno] (WakeResult a)
    waitForResource' mstripe wid wake =
      onAbort (runIO (waitForResource'' wake)) (runIO (cleanup mstripe wid))

||| Destroy a resource instead of returning it to the `Pool1 World a`.
|||
||| Behavior:
||| - If a waiter exists, they are woken with `Nothing`.
||| - Otherwise, no state change occurs (resource is discarded).
|||
||| Guarantees:
||| - Waiters are not left blocked indefinitely.
||| - No resource is reinserted into the cache.
|||
export
destroyResource :  (Nat, Stripe1 World a)
                -> F1 World (Either (List StripeError) ())
destroyResource (stripeid, (MkStripe1 striperef)) t =
  let res    # t := ioToF1 (runElinIO (destroy (stripeid, (MkStripe1 striperef)))) t
      Right res' := res
        | Left err =>
            let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                Right realtimenow' := realtimenow
                  | Left realtimenowerr =>
                      let newerrors := [ MkStripeError stripeid "Data.Pool.destroyResource" (show realtimenowerr) Nothing
                                       , MkStripeError stripeid "Data.Pool.destoryResource" (show err) Nothing
                                       ]
                        in Left newerrors # t
                newerrors := [MkStripeError stripeid "Data.Pool.destroyResource" (show err) (Just realtimenow')]
              in Left newerrors # t
      Right ()   := res'
        | Left errs =>
            Left errs # t
    in Right () # t
  where
    destroy' :  (Nat, Stripe1 World a)
             -> F1 World (Either (List StripeError) ())
    destroy' stripe t =
      restoreSize stripe t
    destroy :  MCancel (Elin World)
            => (Nat, Stripe1 World a)
            -> Elin World [Errno] (Either (List StripeError) ())
    destroy (stripeid, (MkStripe1 striperef)) =
      uncancelable $ \_ =>
        runIO (destroy' (stripeid, (MkStripe1 striperef)))

||| Free resource entries in the stripe that satisfy a predicate.
|||
||| Behavior:
||| - Removes stale entries from cache atomically.
||| - Emits a batched free effect.
||| - Ensures no resource is freed twice or leaked.
|||
||| Guarantees:
||| - Removal is atomic with respect to Stripe.
||| - Freeing happens after commit.
||| - Safe under contention and retries.
|||
private
cleanStripe :  (Entry a -> Bool)
            -> (a -> IO ())
            -> (Nat, Stripe1 World a)
            -> F1 World (Either (List StripeError) ())
cleanStripe isstale free (stripeid, (MkStripe1 striperef)) t =
  let res # t := ioToF1 (runElinIO (cleanStripe' (stripeid, (MkStripe1 striperef)))) t
      Right res' := res
        | Left err =>
            let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                Right realtimenow' := realtimenow
                  | Left realtimenowerr =>
                      let newerrors := [ MkStripeError stripeid "Data.Pool.cleanStripe" (show realtimenowerr) Nothing
                                       , MkStripeError stripeid "Data.Pool.cleanStripe" (show err) Nothing
                                       ]
                        in Left newerrors # t
                newerrors := [MkStripeError stripeid "Data.Pool.cleanStripe" (show err) (Just realtimenow')]
              in Left newerrors # t
      Right ()   := res'
        | Left errs =>
            Left errs # t
    in Right () # t
  where
    step :  Stripe a
         -> StripeStep a
    step (MkStripe available cache queue queuer nextid cancelled) =
      let (stale, fresh) = partition isstale cache
          freedvals      = map (\(MkEntry v _) => v) stale
        in MkStripeStep
             (MkStripe available fresh queue queuer nextid cancelled)
             ( case freedvals of
                 [] =>
                   [None]
                 xs =>
                   [FreeMany free xs]
             )
    cleanStripe'' :  (Nat, Stripe1 World a)
                  -> F1 World (Either (List StripeError) ())
    cleanStripe'' (stripeid, (MkStripe1 striperef)) t =
      casWithEffects (stripeid, (MkStripe1 striperef)) step t
    cleanStripe' :  MCancel (Elin World)
                 => (Nat, Stripe1 World a)
                 -> Elin World [Errno] (Either (List StripeError) ())
    cleanStripe' (stripeid, (MkStripe1 striperef)) =
      uncancelable $ \_ =>
        runIO (cleanStripe'' (stripeid, (MkStripe1 striperef)))

||| Opportunistically clean stale resources from a `Stripe1 World a`.
|||
||| This function performs stripe-local garbage collection of cached resources
||| based on a time-to-live (TTL) policy. It replaces the need for a global
||| collector thread by tying cleanup to normal pool activity.
|||
||| Behavior:
||| - Reads the current monotonic time.
||| - Constructs a staleness predicate using the provided TTL.
||| - Invokes `cleanStripe` to:
|||   - Remove stale entries from the cache.
|||   - Emit `FreeMany` effects for the removed resources.
||| - Effects are executed only after the CAS commit inside `cleanStripe`.
|||
||| Staleness:
||| - A resource is considered stale if:
|||  - now - lastUsed > ttl
||| - Time is measured using `CLOCK_MONOTONIC`, ensuring:
|||  - No sensitivity to wall-clock changes.
|||  - Stable elapsed-time semantics.
|||
||| Concurrency Model:
||| - Cleanup is performed via `cleanStripe`, which uses CAS:
|||  - Stripe state updates are atomic.
|||  - Effects are executed exactly once after commit.
||| - Safe under contention:
|||  - Multiple threads may attempt cleanup concurrently.
|||  - Only one successful CAS applies each transition.
|||  - No resource is freed more than once.
|||
||| Execution Model:
||| - This function performs IO (time retrieval) outside CAS.
||| - The actual mutation and freeing are deferred via `StripeEffect`.
||| - No IO occurs during CAS evaluation.
|||
||| Usage:
||| - Intended to be called opportunistically during:
|||  - `takeResource`
|||  - `putResource`
|||  - `tryTakeResource`
||| - Provides amortized cleanup without background threads.
|||
||| Guarantees:
||| - Stale resources are eventually freed under continued usage.
||| - No interference with active resources or waiters.
||| - No blocking or waiting is introduced.
|||
||| Tradeoffs:
||| - Cleanup is activity-driven rather than time-driven.
||| - Idle stripes may retain stale resources longer.
||| - In exchange:
|||  - No global thread.
|||  - Lower runtime overhead.
|||  - Fully local behavior.
|||
||| Failure Handling:
||| - Crashes if time retrieval fails (consistent with module error policy).
|||
||| Invariants:
||| - Only cached resources are considered for cleanup.
||| - Each freed resource is removed exactly once.
||| - Stripe structure remains consistent after cleanup.
|||
private
cleanStripeIfNeeded :  (ttl : Clock Duration)
                    -> (free : a -> IO ())
                    -> (Nat, Stripe1 World a)
                    -> F1 World (Either (List StripeError) ())
cleanStripeIfNeeded ttl free (stripeid, (MkStripe1 striperef)) t =
  let now    # t := ioToF1 (runElinIO grabMonotonicTime) t
      Right now' := now
        | Left err   =>
            let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                Right realtimenow' := realtimenow
                  | Left realtimenowerr =>
                      let newerrors := [ MkStripeError stripeid "Data.Pool.cleanStripeIfNeeded" (show realtimenowerr) Nothing
                                       , MkStripeError stripeid "Data.Pool.cleanStripeIfNeeded" (show err) Nothing
                                       ]
                        in Left newerrors # t
                newerrors := [MkStripeError stripeid "Data.Pool.cleanStripeIfNeeded" (show err) (Just realtimenow')]
              in Left newerrors # t
    in cleanStripe (isStale ttl now') free (stripeid, (MkStripe1 striperef)) t

||| Return a resource to the `Pool1 World n a`.
|||
||| Behavior:
||| - If a waiter exists, the resource is delivered directly.
||| - Otherwise, it is inserted into the cache with a timestamp.
|||
||| Guarantees:
||| - No resource is lost.
||| - Wakeups are ordered and deterministic.
|||
export
putResource :  Pool1 World n a
            -> (Nat, Stripe1 World a)
            -> a
            -> F1 World (Either (List StripeError) ())
putResource (MkPool1 (MkPoolConfig _ free ttl _ _ _) _) (stripeid, (MkStripe1 striperef)) val t =
  let stripecleanerrs # t := cleanStripeIfNeeded ttl free (stripeid, (MkStripe1 striperef)) t
    in casWithEffects (stripeid, (MkStripe1 striperef)) (\stripe => signal stripe (Deliver val)) t

||| Destroy all resources in all stripes in the `Pool1 World n a`.
|||
||| Behavior:
||| - Removes all cached resources from every stripe.
||| - Frees them via the provided `freeresource` function.
||| - Leaves wait queues untouched.
|||
||| Guarantees:
||| - Each resource is freed exactly once.
||| - No IO occurs during Stripe state transitions.
||| - Safe under contention (uses CAS + effect model).
|||
||| Notes:
||| - This only affects cached (idle) resources.
||| - Resources currently checked out are NOT affected.
|||
export
destroyAllResources :  {n : Nat}
                    -> Pool1 World n a
                    -> MArray World n (LocalPool1 World a)
                    -> F1 World (Either (List StripeError) ())
destroyAllResources (MkPool1 (MkPoolConfig _ freeresource _ _ _ _) _) localpools t =
  go 0 n localpools t
  where
    go :  (o, x : Nat)
       -> {auto v : Ix x n}
       -> {auto 0 prf : LTE o $ ixToNat v}
       -> (arr : MArray World n (LocalPool1 World a))
       -> F1 World (Either (List StripeError) ())
    go o Z     _   t =
      Right () # t
    go o (S j) arr t =
      let MkLocalPool1 stripeid stripe1 # t := getIx arr j t
          cleanedstripe                 # t := cleanStripe (const True) freeresource (stripeid, stripe1) t
          Right ()                          := cleanedstripe
            | Left errs =>
                Left errs # t
        in go o j arr t

||| Acquire a resource from the `Pool1 World n a`.
|||
||| Behavior:
||| - Attempts to take a resource from the local stripe.
||| - Uses a single CAS step to atomically choose between:
|||  - Reusing a cached resource.
|||  - Reserving capacity for new resource creation.
|||  - Enqueuing as a waiter when fully exhausted.
|||
||| Fast Path (Cache Reuse):
||| - If a cached resource exists:
|||  - Remove it from the cache.
|||  - Return it immediately.
||| - `available` is not modified.
||| - The resource already exists and therefore does not consume creation capacity.
|||
||| Creation Path:
||| - If the cache is empty but `available > 0`:
|||  - Atomically decrement `available`.
|||  - Reserve one unit of creation capacity.
|||  - Create a fresh resource outside the CAS section.
|||
||| Wait Path:
||| - If:
|||  - cache is empty.
|||  - and `available == 0`.
||| - Then:
|||  - enqueue a `Waiter`.
|||  - block on `waitForResource`.
||| - The waiter is eventually:
|||  - woken with `Just a` when a resource is returned.
|||  - or `Nothing` when capacity is restored.
|||
||| Capacity Semantics:
||| - `available` represents remaining creation budget.
||| - It is decremented ONLY when creating a brand-new resource.
||| - It is restored when:
|||  - resource creation aborts.
|||  - resources are destroyed.
|||
||| Concurrency Guarantees:
||| - Decision logic is atomic via CAS.
||| - No IO occurs during CAS evaluation.
||| - Effects execute exactly once after successful commit.
||| - Waiters are served FIFO (excluding cancelled waiters).
||| - No lost wakeups.
|||
||| Invariants:
||| - Total live resources never exceeds stripe capacity.
||| - Cached resources are timestamped before insertion.
||| - Waiters exist only inside Stripe state.
|||
export
takeResource :  {n : Nat}
             -> Pool1 World n a
             -> F1 World (Either (Either (List Pool1Error) (List StripeError)) (a, LocalPool1 World a))
takeResource pool@(MkPool1 poolconfig@(MkPoolConfig _ free ttl _ _ _) localpools) t =
  let lp                                                          # t := getLocalPool pool t
      Right lp'@(MkLocalPool1 stripeid stripe1@(MkStripe1 striperef)) := lp
        | Left errs =>
            Left (Left errs) # t
      cleanedstripe                                               # t := cleanStripeIfNeeded ttl free (stripeid, (MkStripe1 striperef)) t
      Right ()                                                        := cleanedstripe
        | Left errs =>
            Left (Right errs) # t
      wake                                                        # t := ioToF1 makeChannel t
      res                                                             : (List (StripeEffect a), Either a (Either () (Nat, Channel (WakeResult a))))
      (effects, res'')                                            # t :=
        casupdate1 striperef (\(MkStripe available cache queue queuer nextid cancelled) =>
                                case cache of
                                  -- fast path
                                  MkEntry v _ :: rest =>
                                    let none : List (StripeEffect a)
                                        none    = [None]
                                        stripe' = MkStripe available
                                                           rest
                                                           queue
                                                           queuer
                                                           nextid
                                                           cancelled
                                        result : Either a (Either () (Nat, Channel (WakeResult a)))
                                        result = Left v
                                      in ( stripe'
                                         , (none, result)
                                         )
                                  -- slow path
                                  []                  =>
                                    case available == 0 of
                                      True  =>
                                        -- enqueue waiter
                                        let none : List (StripeEffect a)
                                            none    = [None]
                                            wid     = nextid
                                            waiter : Waiter a
                                            waiter  = MkWaiter wid wake
                                            stripe' = MkStripe available
                                                               cache
                                                               queue
                                                               (appendQ queuer waiter)
                                                               (S nextid)
                                                               cancelled
                                            result : Either a (Either () (Nat, Channel (WakeResult a)))
                                            result = Right (Right (wid, wake))
                                          in ( stripe'
                                             , (none, result)
                                             )
                                      False =>
                                        -- resource creation slot
                                        let none : List (StripeEffect a)
                                            none    = [None]
                                            stripe' = MkStripe (minus available 1)
                                                               cache
                                                               queue
                                                               queuer
                                                               nextid
                                                                cancelled
                                            result : Either a (Either () (Nat, Channel (WakeResult a)))
                                            result = Right (Left ())
                                          in ( stripe'
                                             , (none, result)
                                             )
                             ) t
      -- Run effects after commit
      effects'                                                    # t := runEffects (stripeid, stripe1) effects t
      Right ()                                                        := effects'
        | Left errs =>
            Left (Right errs) # t
      Right (Right (wid, wake))                                       := res''
        | -- fast path
          Left v =>
            Right (v, lp') # t
          -- create immediately
        | Right (Left ()) =>
            let res  # t := ioToF1 (runElinIO (createWithCleanup poolconfig (stripeid, stripe1))) t
                Left err := res
                  | Right v =>
                      Right (v, lp') # t
                realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                Right realtimenow' := realtimenow
                  | Left realtimenowerr =>
                      let newerrors := [ MkStripeError stripeid "Data.Pool.takeResource" (show realtimenowerr) Nothing
                                       , MkStripeError stripeid "Data.Pool.takeResource" (show err) Nothing
                                       ]
                        in Left (Right newerrors) # t
                newerrors           := [MkStripeError stripeid "Data.Pool.takeResource" (show err) (Just realtimenow')]
              in Left (Right newerrors) # t
      wakeresult                                                  # t := waitForResource (stripeid, stripe1) wid wake t
      Right wakeresult'                                               := wakeresult
        | Left errs =>
            let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                Right realtimenow' := realtimenow
                  | Left realtimenowerr =>
                      let newerrors := [ MkStripeError stripeid "Data.Pool.takeResource" (show realtimenowerr) Nothing
                                       , MkStripeError stripeid "Data.Pool.takeResource" "Data.Pool.waitForResource failed" Nothing
                                       ]
                        in Left (Right $ errs ++ newerrors) # t
                newerrors := [MkStripeError stripeid "Data.Pool.takeResource" "Data.Pool.waitForResource failed" (Just realtimenow')]
              in Left (Right $ errs ++ newerrors) # t
      -- need to create
      Create                                                          := wakeresult'
        | -- woken with resource
          Deliver v =>
            Right (v, lp') # t
        | Cancelled =>
            let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                Right realtimenow' := realtimenow
                  | Left realtimenowerr =>
                      let newerrors := [ MkStripeError stripeid "Data.Pool.takeResource" (show realtimenowerr) Nothing
                                       , MkStripeError stripeid "Data.Pool.takeResource" "impossible" Nothing
                                       ]
                        in Left (Right newerrors) # t
                newerrors := [MkStripeError stripeid "Data.Pool.takeResource" "impossible" (Just realtimenow')]
              in Left (Right newerrors) # t
      res                                                         # t := ioToF1 (runElinIO (createWithCleanup poolconfig (stripeid, stripe1))) t
      Left err                                                        := res
        | Right v =>
            Right (v, lp') # t     
      realtimenow                                                 # t := ioToF1 (runElinIO grabRealTime) t
      Right realtimenow'                                              := realtimenow
        | Left realtimenowerr =>
            let newerrors := [ MkStripeError stripeid "Data.Pool.takeResource" (show realtimenowerr) Nothing
                             , MkStripeError stripeid "Data.Pool.takeResource" (show err) Nothing
                             ]
              in Left (Right newerrors) # t
      newerrors                                                       := [MkStripeError stripeid "Data.Pool.takeResource" (show err) (Just realtimenow')]
    in Left (Right newerrors) # t

||| Safely acquire and use a resource from the pool.
|||
||| This is the primary high-level interface for working with `Pool1`.
||| It ensures that resources are correctly returned or destroyed,
||| even in the presence of exceptions or cancellation.
|||
||| Behavior:
||| - Acquires a resource using `takeResource`.
||| - Executes the user action `f` with that resource.
||| - On normal completion:
|||  - The resource is returned to the pool via `putResource`.
||| - On exception or cancellation:
|||  - The resource is destroyed via `destroyResource`.
|||
||| Concurrency & Masking:
||| - The entire operation runs inside `uncancelable`, ensuring:
|||  - Resource acquisition and release cannot be interrupted.
||| - The user action `f` is executed via `poll`, meaning:
|||  - It *can* be interrupted or cancelled.
||| - If cancellation occurs during `f`, the cleanup handler runs.
|||
||| Cleanup Guarantees:
||| - Exactly one of the following happens:
|||  - `putResource` (success path)
|||  - `destroyResource` (failure or cancellation path)
||| - No resource is leaked or returned twice.
||| - Waiters are properly woken via Stripe effects.
|||
||| Failure Handling:
||| - Exceptions from `f` are propagated.
||| - Exceptions during acquisition or cleanup cause a crash (consistent with the rest of the module’s error handling).
|||
||| Returns:
||| - The result of applying `f` to the acquired resource.
|||
||| Invariants:
||| - Resources are never duplicated or lost.
||| - Pool state remains consistent under concurrency.
||| - All Stripe effects are executed after CAS commit.
|||
export
withResource :  {n : Nat}
             -> Pool1 World n a
             -> (a -> IO r)
             -> F1 World (Either (Either (List Pool1Error) (List StripeError)) (Maybe r))
withResource pool@(MkPool1 _ localpools) f t =
  let res     # t := ioToF1 (runElinIO (withResource' pool f)) t
      Right res'  := res
        | Left err =>
            let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                Right realtimenow' := realtimenow
                  | Left realtimenowerr =>
                      let newerrors := [ MkPool1Error "Data.Pool.withResource" (show realtimenowerr) Nothing
                                       , MkPool1Error "Data.Pool.withResource" (show err) Nothing
                                       ]
                        in Left (Left newerrors) # t
                newerrors := [MkPool1Error "Data.Pool.withResource" (show err) (Just realtimenow')]
              in Left (Left newerrors) # t
      Right res'' := res'
        | Left errs =>
            let Right stripeerrs := errs
                  | Left poolerrs =>
                      Left (Left poolerrs) # t
              in Left (Right stripeerrs) # t
      Just res''' := res''
        | Nothing =>
            Right Nothing # t
    in Right (Just res''') # t
  where
    withResource' :  {n : Nat}
                  -> MCancel (Elin World)
                  => Pool1 World n a
                  -> (a -> IO r)
                  -> Elin World [Errno] (Either (Either (List Pool1Error) (List StripeError)) (Maybe r))
    withResource' pool@(MkPool1 _ localpools) f =
      uncancelable $ \poll => do
        res <- runIO (takeResource pool)
        let Right (res', MkLocalPool1 stripeid (MkStripe1 striperef)) = res
              | Left errs => do
                  let Right stripeerrs = errs
                        | Left poolerrs =>
                            pure (Left (Left poolerrs))
                  pure (Left (Right stripeerrs))
        res'' <- onAbort (poll $ liftIO $ f res') ( do _ <- runIO (destroyResource (stripeid, (MkStripe1 striperef)))
                                                       liftIO (pure ())
                                                  )
        putr <- runIO (putResource pool (stripeid, (MkStripe1 striperef)) res')
        let Right () = putr
              | Left errs =>
                  pure (Left (Right errs))
        pure (Right (Just res''))

||| Attempt to take a resource without blocking.
|||
||| Behavior:
||| - Reads the local stripe and checks availability.
||| - If no resources are available:
|||   - Returns `Nothing` immediately.
|||   - Does NOT enqueue a waiter.
|||   - Does NOT create a resource.
|||
||| - If a resource is available:
|||   - Removes it atomically via CAS.
|||   - Returns `Just (resource, LocalPool1)`.
|||
||| Guarantees:
||| - Non-blocking: never waits on a channel.
||| - No side effects inside CAS.
||| - No waiter allocation.
||| - Safe under contention via CAS retry.
|||
export
tryTakeResource :  {n : Nat}
                -> Pool1 World n a
                -> F1 World (Either (Either (List Pool1Error) (List StripeError)) (Maybe (a, LocalPool1 World a)))
tryTakeResource pool@(MkPool1 _ localpools) t =
  let res     # t := ioToF1 (runElinIO (tryTakeResource' pool)) t
      Right res'  := res
        | Left err =>
            let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                Right realtimenow' := realtimenow
                  | Left realtimenowerr =>
                      let newerrors := [ MkPool1Error "Data.Pool.tryTakeResource" (show realtimenowerr) Nothing
                                       , MkPool1Error "Data.Pool.tryTakeResource" (show err) Nothing
                                       ]
                        in Left (Left newerrors) # t
                newerrors := [MkPool1Error "Data.Pool.tryTakeResource" (show err) (Just realtimenow')]
              in Left (Left newerrors) # t
      Right res'' := res'
        | Left errs =>
            let Right stripeerrs := errs
                  | Left poolerrs =>
                      Left (Left poolerrs) # t
              in Left (Right stripeerrs) # t
      Just res''' := res''
        | Nothing =>
            Right Nothing # t
    in Right (Just res''') # t
  where
    tryTakeResource'' :  {n : Nat}
                      -> MCancel (Elin World)
                      => Pool1 World n a
                      -> F1 World (Either (Either (List Pool1Error) (List StripeError)) (Maybe (a, LocalPool1 World a)))
    tryTakeResource'' pool@(MkPool1 (MkPoolConfig _ free ttl _ _ _) _) t =
      let lp                                                          # t := getLocalPool pool t
          Right lp'@(MkLocalPool1 stripeid stripe1@(MkStripe1 striperef)) := lp
            | Left poolerrs =>
                Left (Left poolerrs) # t
          -- clean stripe if needed
          cleanedstripe                                               # t := cleanStripeIfNeeded ttl free (stripeid, (MkStripe1 striperef)) t
          Right ()                                                        := cleanedstripe
            | Left stripeerrs =>
                Left (Right stripeerrs) # t
          -- attempt fast-path only
          res                                                         # t :=
            casupdate1 striperef (\stripe@(MkStripe available cache queue queuer nextid cancelled) =>
                                  case cache of
                                     [] =>
                                       (stripe, Nothing)
                                     MkEntry v _ :: rest =>
                                       ( MkStripe available
                                                  rest
                                                  queue
                                                  queuer
                                                  nextid
                                                  cancelled
                                       , Just v
                                       )
                                 ) t
          Just v                                                          := res
            | Nothing =>
                Right Nothing # t
        in Right (Just (v, lp')) # t
    tryTakeResource' :  {n : Nat}
                     -> MCancel (Elin World)
                     => Pool1 World n a
                     -> Elin World [Errno] (Either (Either (List Pool1Error) (List StripeError)) (Maybe (a, LocalPool1 World a)))
    tryTakeResource' pool =
      uncancelable $ \_ =>
        runIO (tryTakeResource'' pool)

||| Attempt to acquire and use a resource from the pool without blocking.
|||
||| Behavior:
||| - Tries to take a resource immediately using `tryTakeResource`.
||| - If no resource is available:
|||  - Returns `Nothing` without blocking or creating a resource.
||| - If a resource is available:
|||  - Executes the provided function `f` with the resource.
|||  - Returns `Just result` on success.
|||
||| Resource Handling:
||| - The acquired resource is always returned to the pool via `putResource` after successful execution of `f`.
||| - If an exception or cancellation occurs during `f`:
|||  - The resource is destroyed using `destroyResource` instead of being returned.
|||
||| Cancellation Semantics:
||| - The outer operation is `uncancelable`, ensuring:
|||  - No resource is leaked between acquisition and release.
||| - The user function `f` is executed under `poll`, meaning:
|||  - It remains cancelable.
||| - If cancellation occurs during `f`:
|||  - The resource is safely discarded.
|||  - The pool remains in a consistent state.
|||
||| Concurrency Guarantees:
||| - Does not block waiting for a resource.
||| - Does not enqueue a waiter.
||| - All Stripe transitions (`putResource`, `destroyResource`) are performed via `casWithEffects`, ensuring:
|||  - Atomic state updates.
|||  - No duplicated side effects.
|||  - Deterministic wake behavior.
|||
||| Failure Handling:
||| - Any exception from `f` is propagated.
||| - Internal pool errors result in a crash with diagnostic information.
|||
||| Returns:
||| - `Nothing` if no resource was immediately available.
||| - `Just r` if a resource was acquired and `f` completed successfully.
|||
||| Notes:
||| - This function is the non-blocking counterpart to `withResource`.
||| - It is useful when callers prefer to fallback rather than wait.
|||
export
tryWithResource :  {n : Nat}
                -> Pool1 World n a
                -> (a -> IO r)
                -> F1 World (Either (Either (List Pool1Error) (List StripeError)) (Maybe r))
tryWithResource pool@(MkPool1 _ localpools) f t =
  let res     # t := ioToF1 (runElinIO (tryWithResource' pool f)) t
      Right res'  := res
        | Left err =>
            let realtimenow    # t := ioToF1 (runElinIO grabRealTime) t
                Right realtimenow' := realtimenow
                  | Left realtimenowerr =>
                      let newerrors := [ MkPool1Error "Data.Pool.tryWithResource" (show realtimenowerr) Nothing
                                       , MkPool1Error "Data.Pool.tryWithResource" (show err) Nothing
                                       ]
                        in Left (Left newerrors) # t
                newerrors := [MkPool1Error "Data.Pool.tryWithResource" (show err) (Just realtimenow')]
              in Left (Left newerrors) # t
      Right res'' := res'
        | Left errs =>
            let Right stripeerrs := errs
                  | Left poolerrs =>
                      Left (Left poolerrs) # t
              in Left (Right stripeerrs) # t
      Just res''' := res''
        | Nothing =>
            Right Nothing # t
    in Right (Just res''') # t
  where
    tryWithResource' :  {n : Nat}
                     -> MCancel (Elin World)
                     => Pool1 World n a
                     -> (a -> IO r)
                     -> Elin World [Errno] (Either (Either (List Pool1Error) (List StripeError)) (Maybe r))
    tryWithResource' pool@(MkPool1 _ localpools) f =
      uncancelable $ \poll => do
        res                                                           <- runIO (tryTakeResource pool)
        let Right res'                                                := res
              | Left errs =>
                  let Right stripeerrs := errs
                        | Left poolerrs =>
                            pure (Left (Left poolerrs))
                    in pure (Left (Right stripeerrs))
        let Just (res'', MkLocalPool1 stripeid (MkStripe1 striperef)) := res'
              | Nothing =>
                  pure (Right Nothing)
        res''' <- onAbort (poll $ liftIO $ f res'') ( do _ <- runIO (destroyResource (stripeid, (MkStripe1 striperef)))
                                                         liftIO (pure ())
                                                    )
        putr <- runIO (putResource pool (stripeid, (MkStripe1 striperef)) res'')
        let Right ()                                                  := putr
              | Left stripeerrs =>
                  pure (Left (Right stripeerrs))
        pure (Right (Just res'''))

||| Attempt to reserve one unit of resource creation capacity.
|||
||| Returns False when the stripe has no remaining creation
||| capacity.
|||
private
reserveCapacity :  Stripe1 World a
                -> F1 World Bool
reserveCapacity (MkStripe1 striperef) t =
  casupdate1 striperef
    (\stripe@(MkStripe available cache queue queuer nextid cancelled) =>
      case available of
        Z   =>
          (stripe, False)
        S k =>
          ( MkStripe k
                     cache
                     queue
                     queuer
                     nextid
                     cancelled
          , True
          )
    ) t

||| Prime a Stripe by creating one additional resource.
|||
||| Returns:
||| - Right True if a resource was successfully created.
||| - Right False if no creation capacity was available.
||| - Left errors if priming failed.
|||
||| Existing cached resources are not consumed.
||| No waiter is enqueued by this operation.
|||
private
primeStripe :  PoolConfig a
            -> (Nat, Stripe1 World a)
            -> F1 World (Either (List StripeError) Bool)
primeStripe cfg stripe@(stripeid, _) t =
  let res # t := ioToF1 (runElinIO (primeStripe' cfg stripe)) t
    in case res of
         Right res' =>
           res' # t
         Left err   =>
           let errs # t :=
                 mkStripeErrors stripeid
                                "Data.Pool.primeStripe"
                                (show err)
                                t
             in Left errs # t
  where
    primeStripe' :  MCancel (Elin World)
                 => PoolConfig a
                 -> (Nat, Stripe1 World a)
                 -> Elin World [Errno] (Either (List StripeError) Bool)
    primeStripe' cfg stripe@(stripeid, stripe1) =
      uncancelable $ \_ => do
        reserved <- runIO (reserveCapacity stripe1)
        case reserved of
          False =>
            pure (Right False)
          True  => do
            val <- createWithCleanup cfg stripe
            now <- liftIO (runElinIO grabMonotonicTime)
            case now of
              Left err   => do
                liftIO (freeresource cfg val)
                restored <- runIO (restoreSize stripe)
                errs     <- runIO ( mkStripeErrors stripeid
                                      "Data.Pool.primeStripe"
                                      (show err)
                                  )
                case restored of
                  Left restoreerrs =>
                    pure (Left (errs ++ restoreerrs))
                  Right ()         =>
                    pure (Left errs)
              Right now' => do
                published <- runIO
                  (casWithEffects stripe
                    (\s => publishResource s (MkEntry val now')))
                case published of
                  Left errs =>
                    pure (Left errs)
                  Right ()  =>
                    pure (Right True)

||| Prime the Pool by creating up to count additional resources.
|||
||| Resources are distributed across stripes in rounds.
||| Each round attempts to create one resource per stripe.
|||
||| Returns the number of resources successfully created.
|||
||| Priming stops when:
||| - The requested count is reached.
||| - No stripe has remaining creation capacity.
||| - A resource creation or publication error occurs.
|||
||| Successfully published resources are retained if a later
||| priming operation fails.
|||
export
primePoolN :  {n : Nat}
           -> Nat
           -> Pool1 World n a
           -> F1 World (Either (List StripeError) Nat)
primePoolN count (MkPool1 cfg localpools) t =
  go count count t
  where
    primeRound :  (o, x : Nat)
               -> {auto v : Ix x n}
               -> {auto 0 prf : LTE o $ ixToNat v}
               -> Nat
               -> MArray World n (LocalPool1 World a)
               -> F1 World (Either (List StripeError) Nat)
    primeRound o Z     remaining _   t =
      Right remaining # t
    primeRound o (S j) Z         _   t =
      Right Z # t
    primeRound o (S j) (S k)     arr t =
      let MkLocalPool1 stripeid stripe # t := getIx arr j t
          primed                      # t :=
            primeStripe cfg (stripeid, stripe) t
        in case primed of
             Left errs   =>
               Left errs # t
             Right True  =>
               primeRound o j k arr t
             Right False =>
               primeRound o j (S k) arr t
    go :  Nat
       -> Nat
       -> F1 World (Either (List StripeError) Nat)
    go Z        remaining t =
      Right (minus count remaining) # t
    go (S fuel) Z         t =
      Right count # t
    go (S fuel) remaining t =
      let res # t := primeRound 0 n remaining localpools t
        in case res of
             Left errs        =>
               Left errs # t
             Right remaining' =>
               case remaining' == remaining of
                 True  =>
                   Right (minus count remaining') # t
                 False =>
                   go fuel remaining' t

||| Prime the Pool to its remaining resource creation capacity.
|||
||| When called immediately after newPool, eagerly initializes
||| the entire Pool.
|||
||| Returns the number of resources successfully created.
|||
export
primePool :  {n : Nat}
          -> Pool1 World n a
          -> F1 World (Either (List StripeError) Nat)
primePool pool@(MkPool1 cfg _) =
  primePoolN (fst (poolmaxresources cfg)) pool
