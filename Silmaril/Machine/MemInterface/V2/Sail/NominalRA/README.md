# Sail executions in Neel Krishnaswami's RA machine

Neel Krishnaswami authored the release/acquire machine, finite nominal
histories and source metatheory in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[source notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
[RAState](../../../../../SSA/Krishnaswami/Model/RAState/Defs.lean),
[RAStep](../../../../../SSA/Krishnaswami/Model/RAStep/Defs.lean) and
[RAMachine](../../../../../SSA/Krishnaswami/Model/RAMachine/Thms.lean).
The comparison with [Sail RA](../RA/Thms.lean) and its proofs are new.
No source definition or theorem is changed.

## Contract

Fix a finite set of names. A thread ID on the left of the sum denotes a
view cell. An address on the right denotes a history cell. Byte payloads
carry no names. Initially every view is zero. Mapped bytes have an initial
message at timestamp zero. An unmapped byte has an empty reserved history,
so it can receive a first write. Bytes outside the table are framed.

`step` translates one ordinary single-byte event to the actual read or
write action of `SSA.raMachine`. It requires a successful result with no
fresh names and the exact byte or unit reply. `execution` constructs a
whole nominal run. The simulation tracks each Sail thread view, the
message data and release view at **every** timestamp of each reserved
address, and the modification-order maximum. On a singleton read the
source message's release timestamp for that address is its own stamp.
Joining the two nominal views therefore agrees with Sail's acquire and
source selection. `observes_unique` shows that the resulting partial
heap is uniquely determined.

`of_ra`, `of_tso` and `of_sc` also keep the original Sail control
endpoints and the global word, including every returned byte. Every thread
and location used by that word must be reserved. TSO starts and ends
drained. `store_buffering` inhabits the contract on the four cells for
the typed [SSA store-buffering example](../BlockBridge/README.md).

## Converse and the common SSA dialect

`recover` constructs a Sail execution from every successful nominal
execution on these names. Non-allocating results bind no names. Equality
of these results in the nominal quotient recovers the actual reply and
store. Positive nominal timestamps are fresh only at their location.
To meet Sail's global freshness rule, the reverse simulation maps
timestamp zero to zero and local timestamp `k + 1` at address `a` to
`Nat.pair a k + 1`. This map is strictly increasing at each address.
Different addresses have disjoint positive images. Apply the map pointwise
to thread and release views so that joins and maximal timestamps agree.
The construction permits insertion below an already issued maximum.

`execution_iff` and `runs_iff` give equivalence on the global word,
partial heap and control endpoints. Import [Comparison.Thms](Comparison/Thms.lean)
for `block_iff`, which retains all completing LambdaSSA thread returns,
and `dialect_iff`, which identifies the nominal observations with the
[SSA ranked-write dialect](../DialectBridge.md) for live threads on
mapped ordinary cells. These reverse and three-model proofs are new.

## Limits

The equivalence observes finite successful single-byte loads and stores.
The simulations can choose different numerical timestamps. No mixed-size
access is split into nominal actions. MFENCE, RMW, CAS, allocation,
synchronization, faults, races and infinite executions are outside this
translation. For source scheduler turns, visibility certificates and
framed postconditions see [SchedulerRA](../SchedulerRA.md).

## Check

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.NominalRA.Comparison.Thms
lake env leanchecker --fresh Silmaril.Machine.MemInterface.V2.Sail.NominalRA.Comparison.Thms
```
