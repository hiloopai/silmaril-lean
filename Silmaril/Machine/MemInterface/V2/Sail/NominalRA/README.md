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

## Limits

This is a forward simulation for finite successful loads and stores.
Sail store timestamps are globally fresh. Nominal writes need freshness
only within the target history. No converse or identity of timestamp
choices is assumed. No mixed-size access is split into nominal actions.
MFENCE, RMW, CAS, allocation, explicit synchronization, faults, races
and infinite executions are outside the translation. The result concerns
the nominal memory actions independently of the source pool semantics.

## Check

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.NominalRA.Thms
```
