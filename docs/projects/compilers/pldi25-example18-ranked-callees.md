# Ranked callee simulation in PLDI 2025 Example 18

`Callee.framed_callee_step` matches every target reduction of an admitted
callee under its caller's anonymous let. It uses the actual combined
`Activation.Step` relation, including the overlapping literal zero-store
and let rules from the suffix. It returns the next callee pair or the exact
resumed continuations with related results. Each match reestablishes the
caller frame, retains all private heaplet values, and preserves the public
write permissions. A zero-step source match strictly decreases the rank.
[Lean statements](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Callee/Thms.lean)

## Program relation and private frame

`ProgramRel` is indexed by source table lookup. Related actual arguments
yield a `Body` relation on the two substituted expressions. It admits
literal results, arbitrarily long straight-line sequences of public
one-scalar writes with related values, and administrative result lets
on either side. Dispatch in the per-step theorem gets the source lookup
by inverting reducibility of the filled source call. It then obtains the
installed target and the substituted bodies from `ProgramRel`.
The premise is stated on syntax and installed function definitions.

`World` contains the original `FramedState` and the allocated, public byte
and successful fixed-point borrow access for each permitted place on each
side. Each store inverts the actual target step to an overwrite at its
literal place and constructs the matching source overwrite. The checked
single-head framing lemma preserves the logical token, runtime protector
footprint, well-formedness, and all private heaplets. The two writes keep
the same heap domains, borrow trees and call sets, so the permits remain
valid after other admitted slots take such steps.

The rank counts target lets and writes in the admitted syntax. A
target-only result let consumes no source steps and removes one let.
A source-only let is a state-preserving prefix to the next match. A
matched write reaches the pending poison let and reduces the count of
writes. At the outer return let, the source first discards any pending
administrative results and then discards the related return. Thus it
reaches the caller's source continuation. The same decreasing body
measure gives the finite runs in `complete_call`.

## Scheduler and literal Example 18

`Callee.simulation` has the exact `Concurrent.LocalSimulation` signature
for pools of admitted bodies or calls with admitted continuations. It uses
source pool safety at the selected slot for call dispatch. Its thread
evidence depends only on the paired syntax and the permitted-place
predicate. `Callee.framed_finish` discharges the corresponding scheduler
premise: when the target slot is already a result, any residual source
lets finish in the same shared state, with the related value evidence
reinstalled. These two definitions instantiate #6249 for the restricted
fixed-pool model. The model keeps one shared pure caller frame throughout
and preserves it across schedules of these slots.
[Scheduler adequacy](pldi25-scheduler-adequacy.md)
[#6249](https://github.com/hiloopai/silmaril-lean/pull/6249)

`Callee.resume_example18` uses the actual source lookups and related
arguments for `f` and `g` to derive their finite selected-slot runs. It
retains #6277's pre-activation `Site` and Reserved frame and applies that
proof to the returned state of `f`. The explicit premise that permitted
public writes use other allocations transports their write permissions
through the activation. The returned Active state and retained ownership
after `g` supply #6271's two-step source load and #6262's universal match
of the literal suffix. The suffix uses the observation relation at two
integer zeros.
[Composition theorem](../../../Silmaril/Semantics/Rust/TreeBorrows/PLDI25/Example18/Callee/Example/Thms.lean)
[#6277](https://github.com/hiloopai/silmaril-lean/pull/6277)
[#6271](https://github.com/hiloopai/silmaril-lean/pull/6271)
[#6262](https://github.com/hiloopai/silmaril-lean/pull/6262)

The fixed-frame `LocalSimulation` closes on admitted continuations. The
literal activation changes the phase and heaplet view. The suffix
deallocates, publishes, and erases the call token. A single scheduler
simulation for those phases needs phase-indexed shared-state and
thread evidence, a rank for every stuttering phase transition, and
interference lemmas for peers whose actions change those shared
resources. Extending to general related callees needs the Iris
interpretation of authoritative ownership and related returns, followed by
the satisfiability extraction. Forking and contextual refinement remain
open.

## Frozen anchors

Paths are relative to `coq_artifact/simuliris/theories/`. The artifact ZIP
has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.
[PLDI 2025 artifact](https://zenodo.org/records/15002703/files/coq_artifact.zip)

- `simulation/gen_log_rel.v:29–34` and
  `simulation/closed_sim.v:629–693` give source-indexed lookup, the
  related substituted body, and continuation resumption. Lines 35–54 of
  `closed_sim.v` give the step and stutter cases and framed source
  completion. The no-fork rank above discharges the bounded stutter case.
- `tree_borrows/expr_semantics.v:460–472,498–504`,
  `tree_borrows/bor_semantics.v:918–926` and
  `tree_borrows/lang.v:364–373` give the call, let, byte store, and
  composition of the heap and borrow rules.
- `tree_borrows/logical_state.v:141–172,320–349,798–828,1274–1283`
  describes the private/public split, call ownership, the authoritative
  interpretation, and related results. The Lean projection here keeps
  the runtime footprint as independent evidence.
- `tree_borrows/examples/protected/mutable_reorder_write_up_activated_paper.v:94–136`
  gives the two concrete call continuations and their cleanup.
  [Activation and open-call proof note](pldi25-example18-open-call.md)
