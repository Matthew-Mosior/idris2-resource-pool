# A high-performance striped resource pooling implementation

This library implements a striped resource pool using a pure
[compare-and-swap](https://en.wikipedia.org/wiki/Compare-and-swap) (CAS)
state machine over immutable `Stripe` values. Resource creation, destruction,
and channel communication occur outside CAS evaluation.

> [!NOTE]
> The implementation uses [idris2-ref1](https://github.com/stefan-hoeck/idris2-ref1)
> and [idris2-elin](https://github.com/stefan-hoeck/idris2-elin),
> so you may want to familiarize yourself with these two first.
> CAS is used for state updates, the pool as a whole is not lock-free, since
> acquisition and channel communication can block.

## Features

- Independent stripes with deterministic thread-to-stripe routing.
- Atomic reservation of resource creation capacity.
- Lazy initialization, partial priming, and full priming.
- Stripe-local caching and direct resource handoff to waiting threads.
- FIFO waiter selection with lazy removal of cancellation tombstones.
- Explicit wake results and deferred effects.
- Opportunistic, monotonic-clock-based idle resource cleanup.
- Capacity restoration following resource destruction or failed creation.
- Explicit pool and stripe errors and length-indexed pool arrays.

## Usage

The public API is provided by `Data.Pool`. `PoolConfig` specifies creation and
freeing callbacks, idle TTL, maximum resource count, stripe count, and a label.
The configuration carries proofs that the maximum and stripe count are positive
and that the stripe count does not exceed the maximum. Pass a matching, positive
stripe count to `newPool`.

```idris
import Data.Linear.Ref1
import Data.Nat
import Data.Pool
import System.Posix.Time

config : PoolConfig Nat
config =
  MkPoolConfig
    (pure 0)
    (\_ => pure ())
    (duration 60 0)
    (4 ** LTESucc LTEZero)
    (2 ** (LTESucc LTEZero, LTESucc (LTESucc LTEZero)))
    "example"
```

`newPool` initializes the stripe state without creating any resources. Its
result is an `Either` containing initialization errors or the pool. Operations
return explicit error values where supported by their signatures.

The following examples assume `pool` is a successfully initialized pool:

```idris
-- Create up to two additional resources.
partial <- runIO (primePoolN 2 pool)

-- Fill the remaining creation capacity.
full <- runIO (primePool pool)

-- Acquire, use, and return a resource.
result <- runIO (withResource pool (\r => pure r))

-- Attempt to use an already cached resource without waiting for one.
result <- runIO (tryWithResource pool (\r => pure r))
```

Inspect the returned `Either` values before proceeding. The example uses a
trivial resource, real callbacks may open and close database connections,
sockets, or other reusable handles.

| Function | Purpose |
| --- | --- |
| `newPool` | Initialize empty stripes. |
| `primePoolN` | Create up to a requested number of additional resources. |
| `primePool` | Attempt to fill the remaining creation budget. |
| `takeResource` | Reuse, create, or wait for a resource. |
| `tryTakeResource` | Attempt cache-only acquisition. |
| `putResource` | Return a resource to its originating stripe. |
| `withResource` | Acquire, use, and return a resource. |
| `tryWithResource` | Cache-only counterpart of `withResource`. |
| `destroyResource` | Release or transfer a destroyed resource's slot. |
| `destroyAllResources` | Destroy cached resources across the pool. |

## Model

Each stripe is an independent CAS state machine. The pool distributes its
maximum resource count across the stripes using quotient and remainder, so
assigned capacities differ by at most one.

```text
Pool
  +-- Stripe 0 (independent CAS machine)
  +-- Stripe 1 (independent CAS machine)
  +-- ...
  +-- Stripe n - 1
```

Each stripe owns its creation budget, resource cache, waiter queues, and
cancellation tombstones. State transitions read a snapshot, compute its
replacement, commit via CAS, and execute any deferred effects.

## Stripe as a State Machine

```idris
data Stripe a where
  MkStripe :  (available : Nat)
           -> (cache : List (Entry a))
           -> (queue : Queue (Waiter a))
           -> (queuer : Queue (Waiter a))
           -> (nextid : Nat)
           -> (cancelled : SortedSet Nat)
           -> Stripe a
```

`available` denotes unreserved creation capacity, not the number of idle
resources. `cache` holds timestamped entries. The two queues represent the
ordered waiting threads, `nextid` supplies stripe-local waiter identifiers,
and `cancelled` records cancellation tombstones.

The stripe centralizes shared bookkeeping. Resources checked out by callers,
creation callbacks, pending effects, and channels also participate in the
resource lifecycle and are not fully represented by this snapshot.

### Benefits

Pure transitions make the accounting and waiter-selection rules inspectable
and suitable for deterministic unit tests. Independent stripes reduce shared
state contention, although actual performance depends on workload and runtime.

## CAS Transition Model

```idris
record StripeStep a where
  constructor MkStripeStep
  stripe  : Stripe a
  effects : List (StripeEffect a)
```

`casWithEffects` applies a pure `Stripe a -> StripeStep a` transition using
`casupdate1`. Acquisition and capacity reservation can also return a result
from a CAS transition. Failed attempts discard their candidate effects.

```mermaid
flowchart TD
    A[Read stripe snapshot] --> B[Compute state and effects]
    B --> C{CAS succeeds?}
    C -- No --> D[Discard candidate effects]
    D --> A
    C -- Yes --> E[Execute committed effects]
```

This prevents repeated execution of effects due to CAS retries. It does not
make effect execution atomic with the commit or guarantee effect completion
if the executing thread or callback fails.

## Deferred Effects

Wakeups and resource destruction are performed after a successful commit.
For example, `Wake` communicates with one waiter, `WakeMany` communicates
with several, and `FreeMany` destroys resources removed from the cache.
`None` represents a transition with no external effect.

Resource publication obtains a monotonic timestamp outside CAS and then
atomically selects a live waiter or inserts the timestamped entry into the
cache. This prevents a waiter from being enqueued between the decision to
cache a resource and the actual cache insertion.

## Resource Lifecycle

```mermaid
stateDiagram-v2
    state "Available slot" as Available
    state "Reserved creation slot" as Reserved
    state "Created resource" as Created
    state "Cached resource" as Cached
    state "Checked-out resource" as CheckedOut
    state "Pending delivery" as Delivery
    state "Pending destruction" as Destruction
    [*] --> Available
    Available --> Reserved: Reserve via CAS
    Reserved --> Created: Create outside CAS
    Reserved --> Available: Failed creation, no waiter
    Reserved --> Reserved: Failed creation, transfer slot
    Created --> CheckedOut: Direct acquisition
    Created --> Cached: Prime without waiter
    Created --> Delivery: Prime with waiter
    Cached --> CheckedOut: Acquire
    CheckedOut --> Cached: Return without waiter
    CheckedOut --> Delivery: Return with waiter
    Delivery --> CheckedOut: Receive
    Cached --> Destruction: Cleanup
    CheckedOut --> Destruction: Free resource
    Destruction --> Available: Free completed, no waiter
    Destruction --> Reserved: Free completed, transfer slot
```

## Capacity Accounting

The intended invariant for each stripe is:

```text
stripe_capacity =
    available
  + cached_resources
  + checked_out_resources
  + reserved_creation_slots
  + resources_pending_publication_or_delivery
  + resources_pending_destruction
```

These categories are mutually exclusive lifecycle states. Pending publication,
creation, and destruction are conceptual accounting categories, not additional
fields of `Stripe`. The invariant is maintained by the transition protocol,
not mechanically proven by the current types.

| Operation | Change to `available` |
| --- | ---: |
| Reserve a creation slot | -1 |
| Successfully create a resource | 0 |
| Acquire or return a cached resource | 0 |
| Deliver a resource directly to a waiter | 0 |
| Release a slot with no live waiter | +1 |
| Transfer a released slot to a live waiter | 0 |

In particular, returning an existing resource does not create another slot.
A fully populated stripe can have `available = 0` and a nonempty cache.

## Acquisition

```mermaid
flowchart TD
    A[Select stripe and clean stale entries] --> B[Allocate wake channel]
    B --> C{Cache nonempty?}
    C -- Yes --> D[Remove cached entry]
    C -- No --> E{Creation capacity available?}
    E -- Yes --> F[Reserve one slot]
    E -- No --> G[Enqueue waiter]
    D --> H[CAS commit]
    F --> H
    G --> H
    H --> I{Commit succeeded?}
    I -- No --> C
    I -- Yes --> J{Acquisition decision}
    J -- Reuse --> K[Return cached resource]
    J -- Create --> L[Create outside CAS]
    J -- Wait --> M[Receive WakeResult]
    M -- Deliver --> K
    M -- Create --> L
    M -- Cancelled --> N[Handle cancellation result]
```

### Fast Path

A cached entry is removed atomically without changing creation capacity.
The current acquisition path also performs opportunistic cleanup and allocates
its potential wake channel before the acquisition CAS.

### Creation Path

When the cache is empty and capacity remains, acquisition reserves one slot
before invoking the creation callback. Supported creation failures restore or
transfer that slot using the capacity-release protocol.

### Wait Path

When neither a cached resource nor a creation slot is available, acquisition
registers a waiter and receives a `WakeResult` through its channel.

### Cache-only Acquisition

`tryTakeResource` checks the cache independently of the creation budget. It
returns no resource when the cache is empty and neither creates a resource
nor registers a waiter. It may still perform cleanup callbacks and CAS retries,
so it does not imply a strict execution-time bound.

## Priming the Pool

Pool initialization is lazy by default. Priming allows callers to create
resources eagerly, for example to move database connection establishment out
of the first request's critical path.

```idris
primePoolN :  {n : Nat}
           -> Nat
           -> Pool1 World n a
           -> F1 World (Either (List StripeError) Nat)

primePool :  {n : Nat}
          -> Pool1 World n a
          -> F1 World (Either (List StripeError) Nat)
```

`primePoolN` creates up to the requested number of **additional** resources,
not a target total cache size. It visits stripes in rounds, attempting one
reservation per stripe per round. `primePool` uses the configured maximum as
its request bound. Both stop when the requested count is reached or a complete
round finds no creation capacity. On success, the result counts newly created
and successfully published resources.

For a quiescent pool with eight resources and three stripes:

| Operation | Stripe 0 | Stripe 1 | Stripe 2 | Total cached |
| --- | ---: | ---: | ---: | ---: |
| `newPool 3 config` | 0 | 0 | 0 | 0 |
| `primePoolN 3 pool` | 1 | 1 | 1 | 3 |
| `primePool pool` | 3 | 3 | 2 | 8 |
| `primePool pool` again | 3 | 3 | 2 | 8 |

A partial final round favors the stripes visited first by the traversal.
Priming does not consume cached resources, enqueue new waiters, or exceed the
available creation budget through competing reservations.

```mermaid
flowchart TD
    A[Visit stripe] --> B{Reserve one creation slot via CAS?}
    B -- No --> C[Skip stripe]
    B -- Yes --> D[Create outside CAS]
    D --> E{Creation succeeded?}
    E -- No --> F[Restore or transfer slot]
    E -- Yes --> G[Obtain timestamp outside CAS]
    G --> H{Timestamp succeeded?}
    H -- No --> I[Free resource then release slot]
    H -- Yes --> J[Publish via CAS]
    J --> K{Live waiter selected?}
    K -- Yes --> L[Wake with Deliver]
    K -- No --> M[Cache timestamped entry]
    L --> N[Count successful publication]
    M --> N
```

Primed resources are published to the stripe that reserved their capacity.
If a live waiter exists at publication time, it takes priority over caching.
Concurrent use can therefore reduce the number of idle resources even while
priming is in progress.

Priming is bounded but not transactional: resources published before a later
failure remain in the pool. An error result does not report their count.
Repeating full priming on a quiescent, fully populated pool creates nothing.
Priming does not itself replace expired entries, cleanup must first release
their capacity.

## FIFO Queue Design

`queue` holds the front of the waiter queue and `queuer` holds its appended
tail. `normalize` concatenates them in that order. Both are in FIFO order,
the tail must not be reversed when it was populated using `appendQ`.

Appending with `appendQ` is linear in the tail length. FIFO here describes
selection order among live waiters, not global thread scheduling or completion
order across independent stripes.

## Cancellation Model

The `SortedSet Nat` of cancellation tombstones allows the waiter queue to
remain immutable. When a cancellation marker has been registered before
selection, `dequeueLive` skips that waiter, removes its marker, and continues
to the next live waiter.

```mermaid
stateDiagram-v2
    [*] --> Queued
    Queued --> Marked: Register cancellation
    Marked --> Skipped: Dequeue and remove tombstone
    Queued --> Selected: CAS selects live waiter
    Selected --> Received: Channel handoff completes
    Selected --> Unresolved: Waiter disappears before receipt
    Skipped --> [*]
    Received --> [*]
```

The protocol handles cancellation markers registered before waiter selection.
It does not yet provide a complete acknowledgement or recovery protocol for
cancellation after selection but before receipt of a wake.

## Wake/Create Duality

```idris
data WakeResult a
  = Deliver a
  | Create
  | Cancelled
```

`Deliver` transfers an existing resource. `Create` transfers an already
reserved creation slot, so the receiving waiter must not decrement capacity
again. `Cancelled` represents a wake with no resource or slot transfer.

When a creation slot is released, the pool either transfers it to the first
live waiter or increments `available` if no live waiter exists.

## Stripe Locality - Deterministic Thread-to-Stripe Routing

A thread selects a stripe using its thread ID and the stripe count. With a
single stripe, selection always uses index zero. Returning a resource using
the stripe obtained during acquisition preserves resource locality.

```mermaid
flowchart TD
    T0[Thread 0] --> S0[Stripe 0]
    T1[Thread 1] --> S1[Stripe 1]
    T2[Thread 2] --> S0
    T3[Thread 3] --> S1
    S0 --> C0[Stripe 0 resource cache]
    S1 --> C1[Stripe 1 resource cache]
```

### Resource Reuse Cycle

```mermaid
flowchart TD
    A[Select local stripe] --> B{Cached resource available?}
    B -- Yes --> C[Acquire cached resource]
    B -- No --> D[Create or wait for resource]
    D --> E[Use resource]
    C --> E
    E --> F[Return to originating stripe]
    F --> G{Live waiter exists?}
    G -- Yes --> H[Deliver directly to waiter]
    G -- No --> I[Cache timestamped resource]
    H --> E
    I --> B
```

Priming visits stripes directly rather than relying on thread routing. A
resource created for one stripe is not automatically migrated to another.
This avoids global cache contention but can leave one stripe exhausted while
another has idle resources. Logical stripe affinity does not guarantee CPU
cache residency or physical thread affinity.

## Opportunistic Cleanup

There is no background collector. `cleanStripeIfNeeded` checks cached entries
against the configured TTL using monotonic time during ordinary operations.
An inactive stripe can retain expired entries until its next cleanup or an
explicit `destroyAllResources` call.

Cleanup first removes stale entries atomically. The `FreeMany` effect then
runs each destruction callback and releases that resource's creation slot
only after the callback completes. The shared `releaseCapacity` primitive
also underlies `restoreSize`, avoiding a recursive effect interpreter.

```mermaid
flowchart TD
    A[Identify stale cache entries] --> B[CAS remove entries]
    B --> C[Execute FreeMany]
    C --> D[Free one resource outside CAS]
    D --> E[CAS releaseCapacity]
    E --> F{Live waiter?}
    F -- Yes --> G[Transfer slot via Wake Create]
    F -- No --> H[Increment available]
    G --> I{More removed resources?}
    H --> I
    I -- Yes --> D
    I -- No --> J[Finish]
```

The initial cleanup CAS does not restore capacity: removed resources may
still be physically live until their destruction callbacks finish. Restoring
capacity early could permit replacement creation before destruction completes.

`destroyAllResources` applies this mechanism across the stripes. It removes
idle resources, not resources currently checked out, and is not a permanent
pool shutdown operation. Call it when finished with the pool, no GC finalizer
or periodic collector is relied upon.

The slot-only `destroyResource` API does not receive a resource value or free
callback. Its caller must ensure physical destruction before releasing the
slot. Do not release the same slot twice.

## Comparison to Haskell's resource-pool

Both libraries support striped reuse and lazy resource creation. The key
architectural distinction is the explicit representation of CAS transitions
and their deferred effects in this implementation. Haskell's
[resource-pool](https://hackage.haskell.org/package/resource-pool) has used
STM-based stripe bookkeeping and a background idle-resource collector, details
vary across releases.

| Feature | Haskell resource-pool | idris2-resource-pool |
| --- | --- | --- |
| State update | STM in the reference design | CAS snapshot replacement |
| Wake protocol | Transactional queue coordination | Explicit `WakeResult` |
| Cancellation | Runtime exception handling | Tombstone-based selection |
| Idle cleanup | Background collector | Activity-driven cleanup |
| Priming | Application-managed in reference design | `primePool`, `primePoolN` |
| Configuration | Runtime validation | Dependent configuration proofs |
| Effects | IO outside STM transactions | Explicit post-CAS effect values |

Both approaches separate retryable state computation from external IO.
The Idris2 design makes the transition and wake intent directly inspectable,
it does not automatically establish stronger exception safety or performance.

## Testing

- Acquisition and reuse
- Destruction
- Resource bounds
- Idle cleanup
- Waiter resumption
- FIFO selection
- Stripe locality
- Creation-slot handoff
- Priming

The recovery and cancellation fixtures exercise state transitions directly,
they do not establish arbitrary IO exception or asynchronous cancellation
safety.

Run the test suite with:

```sh
pack test resource-pool
```
