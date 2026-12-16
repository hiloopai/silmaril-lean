# Byte ownership for Sail bulk calls

Neel Krishnaswami authored *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[source notice](../../../../../../NOTICES/KrishnaswamiSSA/README.md)
and the [SSA range algebra](../../../../../SSA/RangeCSL/README.md)
for the correspondence with `lean/SSA/{Run,Thread,Conc}`.
These are new Silmaril proofs about the existing
[Sail Bulk](../Bulk/README.md) handlers. The pinned port is unchanged.

## Contracts

Import [Thms](Thms.lean) or [Execution.Thms](Execution/Thms.lean).
Open `Silmaril.Machine.MemInterface.V2.Sail.RangeCSL` and
`Silmaril.SSA.RangeCSL`.

1. Split the global resource with `SSA.SepAlg.Join h f w`.
   `Agrees w (p.view s)` interprets every owned payload in the machine.
   `OwnsCall h c` demands full destination shares and positive source
   shares. An overlap uses the same resource twice for access checks.
   The machine can contain other bytes. `written_eq` proves the partial
   view's fallback irrelevant on the destination.
2. `memset` replaces an exact slice with the low eight bits.
   `memcpy` takes a separated writer and reader, derives the Bulk
   nonalias guard, and returns the same reader beside the copied slice.
   `memmove` updates any two subranges of one owned buffer using its
   original contents, in either direction and at identical addresses.
   `port_rule` also handles nonuniform permissions outside the destination.
   `permissions_unchanged` preserves the exact domain and shares.
   `fill_initialized` and `copy_representation` track initialization
   and provenance. A representation copy can carry uninitialized data.
3. Supply `Bulk.Allowed (p.policy t s) c` separately. This checks lifetime
   and permissions as specified by the port, nonwrapping bounds, memcpy
   nonoverlap and the isolation gate. `private_allowed` derives the
   ordinary SC private-object gate from numeric bounds and quantified
   mapping/ordinary-byte facts without expanding a list of addresses.
   Even zero-length calls need eligible pointers below the address limit.
4. `port_rule` gives success of both specification and directional
   in-place loop, the original frame and agreement with the new state.
   `handler_rule` characterizes every reply of the attached extra handler.
   `ssa_rule` gives both directions for the lowered LambdaSSA application
   after successful argument decoding. Use `Bulk.SSA.hasType` for the
   variable types. `sc_rule` gives the exact isolated sequence of Sail
   loads and stores via `Bulk.SC.execution`.

## Interference boundary

`after_commute` is an equality of resource updates for separately owned
calls. `stable` preserves the same caller resource through any finite
sequence of successful calls owned by its complement. The other issuers
and arguments may vary. The isolation policy is rechecked at each call.
This does not prove policy stability, lock ownership, race freedom under
arbitrary environment steps, or an atomicity theorem for interleaved
byte loops. A client using a mutex must establish its guard and exclude
unprotected access throughout the loop. SC replay is for ordinary mapped
bytes. The rule does not cover volatile or atomic accesses or weak memory.

```sh
lake build --wfail +Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Execution.Thms
lake env leanchecker --fresh Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.Execution.Thms
```
