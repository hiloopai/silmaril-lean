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

## Native concurrent rules

[Concurrent.Thms](Concurrent/Thms.lean) connects this algebra directly
to Neel Krishnaswami's `lean/SSA/Ref/RulesStep.lean` and
`lean/SSA/Conc/{Model,Step,StepTot}.lean`. Use the `Concurrent` namespace.
The resource machine has two actions, bulk and scheduler choice. The
bulk argument is the resolved call and the ghost is the initial local
resource. The postcondition specifies the destination reply and the
updated local resource. Thread and lock names are nominal. Byte
addresses, payloads, call arguments and replies are discrete.

* `domain` characterizes enabled bulk steps by the fixed policy and
  ownership. `success` gives the singleton nominal result. `localAct`
  proves safety under extension, framing and movement to a different
  frame. `equivariant`, `noInvent`, `w1` and `spec_valid` discharge
  the model premises of `op` and `op_total`. These are the source
  `CValidReg` and `CValidRegT` continuation rules. The total rule requires
  a total continuation. `threads` gives a concrete interpretation with
  level-zero exact-resource formulas. The rules permit arbitrary thread
  interpretations of this model.
* [Typing.Thms](Typing/Thms.lean) provides `specs` for `CDer.op`,
  `specs_valid` for both actions, `w2` and `deterministic` for bulk.
  `valid` instantiates `lean/SSA/Conc/EffStd.lean` for derivations
  excluding both effect-equality rules. The client supplies the effect
  algebra and derivation. There are no new signature equations.
* `loop_domain` relates enabledness to normal loop completion on an
  owned resource. `realizes` gives simultaneous nominal, handler and
  loop outcomes. `framed_ssa` starts at the actual lifted concurrent
  precondition beside an arbitrary concurrent frame. When the decoded
  instruction agrees with the argument, every normal evaluation is
  characterized, the lifted postcondition holds at that reply and the
  frame, tokens and obligations survive. The physical port must admit
  the modeled guard **at this state and issuer**. A frozen policy by
  itself cannot justify a later call after a free or lock transfer.
* [Shift.shift](Shift/Thms.lean) supplies an inhabited precondition,
  register file and private SC guard. For every 64-bit count and
  arbitrary initial bytes, it moves a prefix one byte to the right.
  The result includes both executions and the exact snapshot everywhere.
* [Process.Thms](Process/Thms.lean) offers an alternative client API
  through `Silmaril.SSA.SeparationInstitution.Native.resource`.
  `Process.triple` preserves an arbitrary shared bank and frame.
  `Process.step_iff` links its enabled step to the actual port on
  agreeing states. This is a single completed call, with the shared
  process state unchanged. Applications such as SQLite must justify
  the policy and relate that state to any concrete mutex table.

The abstract machine faults outside the ownership and normal-return
domain. It does not simulate physical UB, diagnostic errors or blocking
there. These are action and continuation results. No identification of
whole Sail schedules with the source thread pool is assumed.

## Interference inside an SC loop

[Interleaving.Thms](Interleaving/Thms.lean) additionally allows gaps
before each load, before each store, and after the loop. Each gap
preserves the values at every address owned by the caller, including
shared reads. Its other endpoints are unrestricted. The issuer retains
its loaded byte across a gap. Reads and writes are the original
`Control.sc` requests with the same event labels as `Bulk.SC.iteration`.

Given initial agreement, ownership and the checked SC guard,
`Interleaving.execution_iff` characterizes **all endpoints** of this
relation by agreement with the updated local resource. The reverse
direction uses an isolated run followed by a permitted final gap.
`other_call` proves the gap condition for a successful bulk call
owned by a compatible frame. `trans` composes such gaps.
This is a value-preservation assumption. It alone cannot rule out
same-value racing writes, prove a lock protocol, or constrain
observations of intermediate stores. The theorem is about terminating
endpoint observations and carries no scheduling or liveness guarantee.

```sh
for topic in Typing Shift Interleaving Process; do
  mod=Silmaril.Machine.MemInterface.V2.Sail.RangeCSL.$topic.Thms
  lake build --wfail "+$mod"
  lake env leanchecker --fresh "$mod"
done
```
