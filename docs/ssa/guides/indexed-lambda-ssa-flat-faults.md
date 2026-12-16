# Faults, pending calls and packed paths in flat λSSA

**Neel Krishnaswami** wrote *λ_SSA, ordinary SSA, and the label calculus*
(`notes/ssa.md`, §§1–2, revision `80df7eaef18731316a51ccf036a32b6eb662b033`).
See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The native calculus follows **Jad Ghalayini and Neel Krishnaswami**,
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
See also [Ghalayini’s thesis notice](../../../NOTICES/imbrem-thesis/README.md).
The machine comparison, fault proofs and pointwise packing results here
are new Silmaril work. The pinned development is unchanged.

This extends [indexed flat tables](indexed-lambda-ssa-flat.md) and
[infinite paths under padding](indexed-lambda-ssa-flat-infinite.md).
It addresses the flat CFG comparison in the [integration guide](../ssa-v2/integration.md).
Import [`Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Thms`](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Faults/Thms.lean).
Below, `Padding` belongs to `Flat.Infinite` and `Packed` to `Flat.Faults`.

## What a run can report

Two legal paddings of the same graph satisfy the existing
`LambdaSSA.Region.Obs` for **all** instruction, fault and divergence
models. Use [`Padding.obs`](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Faults/Native.lean).
For a native binary input use `Padding.native_append_obs`. A legal
padding keeps the entry and original blocks under expansion, preserves
internal indices and moves exit `b + i` to `B + i` when the block
count grows from `b` to `B`. The added bodies are arbitrary.

The comparison also retains observations that a test of finite
successful returns alone cannot distinguish.

| Observation | What must happen | Results on a padding witness |
| --- | --- | --- |
| Normal or exceptional exit | A successful jump to a declared outward offset. Its classification may depend on the offset, payload and final state. | `exit_at_iff`, `classified_exit_iff`, `exit_prefix_iff` |
| Request | A finite native machine run reaches `.request f a k` in state `m`. The continuation is existential. | `requests_iff` |
| Abortive fault | A reached request admits `faults f a m t`. The final state `t` may differ from `m`. | `fault_iff`, `fault_invokes_iff`, `fault_prefix_iff` |
| Blocked call | At this request there is no successful reply, no primitive fault and no certified primitive divergence. | `blocked_iff` |
| Divergence | An infinite transfer path or a reachable call certified by `prim`. | `internal_iff`, `external_iff` from the preceding development |

The three primitive relations are independent. These are observations of
**possible runs**. One input can admit both a successful return and a
fault, or one blocked path and another that makes progress.
`Faults.request_step_iff` characterizes the weaker test of having no
next native step at a request. The stronger `Blocked` excludes the
other two outcomes. Neither test predicts what a scheduler might do if
another thread changes the state. A malformed elimination can stop
without ever presenting a request.

### Observe a call with no labels

This written entry cannot jump anywhere. Its zero-arm switch still
requests opcode 9 on a captured value. The native self-loop supplied
by `pad` remains unreachable.

```lean
module

import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Thms

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA
open Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite Silmaril.SSA.IndexedLambdaSSA.Flat.Faults

private def g : FiniteCFG .indexed Nat 0 0 1 :=
  ⟨.switch (.indexed (.inl rfl)) (.op 9 (.bv 0)) Fin.elim0, Fin.elim0⟩

private def noneReply (_ : Nat) (_ : Value Unit) (_ : Nat) (_ : Value Unit) (_ : Nat) := False

example : Requests noneReply (fun _ => .unit) g.pad.erase 5 9 .unit 5 :=
  (Padding.pad g).requests_iff.mpr ⟨.entry, .refl, .inl (.primitive .var ⟨rfl, rfl, rfl⟩)⟩
```

[The machine proof](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Faults/Requests.lean)
uses Isotope’s [resumable control stack](../../../Silmaril/SSA/Isotope/LambdaSSA/Semantics/Resumption/Thms.lean).
`Faults.fault_requests_iff` constructs the run up to a failing call
and reconstructs a big-step fault backwards through the machine frames.
A singleton test for the opcode, argument and state therefore detects
the pending request without assuming a primitive failure. On the indexed
side, `Invokes` and `Fails` follow finitely many transfers and a selected
operand prefix. An unrelated infinite backedge cannot pass these tests.

All theorems allow a history in machine state. With `record instr emit`,
successful calls append their events in order. A request observes that
history immediately before the call. The fault relation can update
the history explicitly. No events inside a divergent primitive are inferred.

## Pointwise paths after packing

The [native packed execution](../../../Silmaril/SSA/Isotope/LambdaSSA/Rewrite/Theory/Closure/Paper/Category/Singleton/Iteration/FlatDispatcher/Execution/Thms.lean)
has one dispatcher block and one outward sum. The comparison requires
a typing derivation for the enlarged native table. **Any number of
captures** is allowed. The operational proof needs no determinism,
totality, fairness or type-preservation hypothesis on primitive replies.

| Source position | Packed position |
| --- | --- |
| Entry | Entry |
| Block `i`, payload `v`, state `s` | Block zero, payload `packedExitValue i v`, state `s` |
| Exit `j`, payload `v`, state `t` | Exit zero, payload `packedExitValue j v`, state `t` |

[`Packed.encode` and `Packed.decode`](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Faults/Packed/Points.lean)
are inverse on the image. `packed_successors` describes the **entire**
set of possible next dispatcher points. `packed_path_iff` transports
a specified infinite stream. [`packed_path_unique`](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Faults/Packed/Paths.lean)
proves that every actual dispatcher stream has a unique original.
`packed_prefix_reflect` decodes finite sequences through their last
observed position. The [terminal rules](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Faults/Packed/Terminal.lean)
match a fault or return after exactly those jumps. `packed_requests_iff`
and `packed_blocked_iff` compare native machine offers.

```lean
module

import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Thms

open Silmaril Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA
open Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite Silmaril.SSA.IndexedLambdaSSA.Flat.Faults

example {τ : Type} [TypeFormers τ] [HasTy Nat τ]
    {b B e n : Nat} {β : BoundCtx τ n} {R : Fin B → τ} {D : Fin e → τ}
    {g : FiniteCFG .mixed Nat b e n} {h : LambdaSSA.FiniteCFG Nat B e n}
    (d : Padding g h) (typed : h.HasType β R D)
    (instr : Nat → Value Unit → Nat → Value Unit → Nat → Prop)
    (env : LambdaSSA.Semantics.Env Unit) (trace : Nat → Point Unit Nat)
    (run : IsPath (Packed.transfer instr env typed 0) trace) :
    ∃! path, IsPath (Transfer instr env g 0) path ∧ Packed.encode ∘ path = trace :=
  (d.packed_path_unique typed trace).mp run
```

The points are completed internal jumps. Routing introduces extra
administrative reductions. A literal pointwise identity of raw block
numbers and payloads fails even for a loop at block one. The comparison
does not equate intermediate continuation stacks or administrative
step counts. The earlier whole-program coinductive divergence theorem
for packing assumes no captures. The new stream theorem for arbitrary
captures is stated at the outer transfer boundary.

## Malformed targets and exception conventions

- Scoped jump targets use `Fin (b + e)`. `no_invalid_exit` rules out an
  out-of-range native return. `packed_decode` rules out malformed
  dispatcher tags and tags pointing into the padding. `packed_eval_iff`
  rules out malformed packed returns. These facts apply from the entry.
- Raw λSSA stores natural-number labels without an exit count.
  [`Faults.raw_exit`](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Faults/Runs.lean)
  shows that any `b + j` can escape as `j`. `unshifted_not_obs`
  refutes arbitrary insertion without relocation. Label zero of a
  zero-block graph becomes a backedge if block zero is appended there.
- The calculus has no distinguished exception label. Choose a predicate
  on declared offsets for `classified_exit_iff` or
  `packed_classified_exit_iff`. An abortive primitive exception
  instead uses a fault relation, optionally indexed by the exception.
  No handler, unwinding rule or invalid-target trap is implicit.

## Reproduce

The [regressions](../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Faults/Checks.lean)
exercise these distinctions, binary products and nullary, unary and larger
switches. This development concerns finite flat tables. It supplies no
new adequacy theorem for nested regions or ordered interaction trees.

```sh
root=Silmaril.SSA.IndexedLambdaSSA.Flat.Faults
make check CHECK_TARGETS="+$root.Thms +$root.Checks"
lake env leanchecker --fresh "$root.Thms"
lake env leanchecker --fresh "$root.Checks"
```
