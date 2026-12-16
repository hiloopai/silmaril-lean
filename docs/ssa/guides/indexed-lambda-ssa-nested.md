# Nested indexed λSSA and binary lowering

**Neel Krishnaswami** wrote *λ_SSA, ordinary SSA, and the label calculus*
(`notes/ssa.md`, §§1–2, revision `80df7eaef18731316a51ccf036a32b6eb662b033`).
See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The native region calculus follows **Jad Ghalayini and Neel Krishnaswami**,
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
See also [Ghalayini’s thesis notice](../../../NOTICES/imbrem-thesis/README.md).
The interpreters, comparisons and counterexamples below are new Silmaril work.
They leave the pinned development unchanged.

Import [`Silmaril.SSA.IndexedLambdaSSA.Nested.Thms`](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Thms.lean).
Names below are relative to `Silmaril.SSA.IndexedLambdaSSA.Nested`.
This answers the nested native λSSA part of the [integration guide](../ssa-v2/integration.md).
It covers every [written expression and region](../../../Silmaril/SSA/IndexedLambdaSSA/Defs.lean),
including CFGs in entries, blocks and switch arms, with any number of captures or exits.

## Choose the observation

| Compare the source with | Lower and reflect | Compare an independent binary candidate |
| --- | --- | --- |
| Native returns, faults and divergence | [`expr_eq`, `region_eq`](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Operational.lean) | `candidate_iff` |
| Exact exchanges, stores and endpoints of the resumption machine | [`Trace.lower_iff`](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Traces.lean) | `Trace.candidate_iff` |
| Weak interaction trees with arbitrary primitive interpretations | [`expr_tree`, `region_tree`](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Interaction.lean) | `tree_candidate_iff` |

The comparisons are pointwise. They require no typing, determinism, progress,
purity, reachability or flattening assumption. In a stateful model, supply
independent relations `I` for successful replies, `F` for primitive faults
and `D` for divergent primitive inputs. Theorems concern possible executions.
A signature may also impose a typing judgment on the programs.

## Saved environments and ordered operands

[`Operations.expr` and `Operations.region`](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Defs.lean)
recurse directly on the written syntax. The two interpretations are
[`runs`](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Outcomes.lean)
and [`trees`](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Trees.lean).
The source never builds a binary term, table or private CFG.

- Unit packs zero fields. Singleton packing and tagging introduce no wrapper.
  Larger tuples evaluate once, left to right, with shared intermediate states.
  Projection evaluates the entire operand and checks just the shapes on its path.
- A switch evaluates its scrutinee once. The final alternative needs no extra
  left tag. Only the selected arm gets a payload. The proof for a right branch
  skips the compiler temporary under this binder, even through nested CFGs.
  An empty switch can fault, diverge or offer a call while evaluating its
  operand. A successful operand leaves it stuck. `abort_no_transfer`
  rules out even a first transfer to the private block.
- In a frame with `b` blocks, a jump below `b` extends the **saved frame
  input** with the new payload at zero. Other jumps leave the frame with
  offset reduced by `b`. The outermost label is a natural number.
  `label_lt` bounds it when the expansion is scoped. With no exits, that
  premise rules out all returns. Exceptional exits designated by a client
  retain their label, payload and final state.

`transfers_eq`, `prefix_iff` and `path_iff` keep the exact completed jumps
at a frame, including payloads and states. [`cfg_diverges_iff`](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Graph.lean)
adds a second possibility to an infinite sequence of transfers. A reachable
child can itself diverge. The proof reuses the points, reachability, native
finite-run and request rules from the [flat comparison](indexed-lambda-ssa-flat-faults.md).

Here the same variable index reads two different slots. The entry sends the
second capture. The block reads the first capture underneath the new payload.

```lean
module
import Silmaril.SSA.IndexedLambdaSSA.Nested.Thms

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA
open Silmaril.SSA.IndexedLambdaSSA.Nested
open LambdaSSA.Resumption (Run startRegion doneRegion)

private def g : Region .indexed Bool :=
  .cfg (.br 0 (.var 1)) 1 (fun _ => .br 1 (.var 1))

example (I : Bool → Value Nat → Nat → Value Nat → Nat → Prop)
    (ρ : LambdaSSA.Semantics.Env Nat) (s : Nat) :
    Run I (startRegion ρ g.expand) s (doneRegion 0 (ρ 0)) s := by
  apply (run_iff (F := fun _ _ _ _ => False) (D := fun _ _ _ => False)).mp
  exact ⟨.block 0 (ρ 1) s, .single ⟨by decide, ρ 1, s, ⟨rfl, rfl⟩, rfl, rfl⟩,
    by decide, ρ 0, s, ⟨rfl, rfl⟩, rfl, rfl⟩
```

## Complete histories

[`Trace.Observation`](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Traces.lean)
records a list or stream of opcode, argument and reply triples, with the
store at every exchange boundary. `Trace.Admits` checks each transition
against `I`. For a list only the stores from zero through its length matter.
The endpoint distinguishes the following possibilities.

| Endpoint | Meaning after the exact prefix |
| --- | --- |
| `.ret j v` | Exit with label and value. |
| `.call f x .pending` | Request reached, regardless of responses. |
| `.call f x .blocked` | In the original store, no success, fault or divergent call. |
| `.call f x (.fault t)` | The fault relation admits final store `t`. |
| `.call f x .divergent` | The primitive divergence predicate holds. |
| `.silent` | Infinitely many further administrative steps. |
| `.stuck` | No administrative step, pending request or region return. |

The [replay relation](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Script.lean)
advances a cursor once per successful response. The written test uses the
independent interpreter, with singleton fault probes to detect offers. The
binary test runs the native stack machine. `Trace.Admits.step` projects each
replay step to the actual model. Prescribing replies makes replay deterministic.
`Trace.productive_iff` proves that consuming arbitrarily long prefixes of
**the same** script is equivalent to one infinite execution visiting every cursor.
`Trace.silent_iff` and `Trace.stuck_iff` require that the next script row is
absent. Reaching the end of the script alone cannot establish blocking.

[`native_forever_iff`](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Machine.lean)
identifies internal divergence with an infinite stream of actual small steps.
[`divergence_cases`](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Projection.lean)
adds a finite prefix reaching a divergent primitive. `Trace.record_run`
records any finite run. `Trace.internal_record_iff` characterizes existence
of internal divergence by a silent tail or an infinite history. Forgetting
histories recovers the native outcomes in the same model.

```lean
module
import Silmaril.SSA.IndexedLambdaSSA.Nested.Thms

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA
open Silmaril.SSA.IndexedLambdaSSA.Nested

example (I : Bool → Value Nat → Nat → Value Nat → Nat → Prop)
    (F : Bool → Value Nat → Nat → Nat → Prop) (D : Bool → Value Nat → Nat → Prop)
    (ρ : LambdaSSA.Semantics.Env Nat) (r : Region .mixed Bool) (c : LambdaSSA.Region Bool)
    (h : Trace.binary I F D ρ r.expand = Trace.binary I F D ρ c) :
    (runs I F D).region ρ r = native I F D ρ c :=
  Trace.outcomes_of_traces ((Trace.candidate_iff I F D ρ r c).mpr h)
```

## Institutions and the inverse

Binary quotation works on **all** native regions. Use `quote_eq`,
`Trace.quote_iff` or `quote_tree`. `canonical` is a bijection on fixed points
of quote after expansion. On all spellings use `(Region.presentation p).equiv`
on classes of identical expansion. `Boundary.raw_noninjective` exhibits a
unary switch and a let with the same expansion. The typed split admits
independently typed spellings on the source side and every typed native
region at the same context and ordered exits. Binary typability of one
expansion need not validate the arities of the original spelling.

| Institution | Sentences, models and signature change |
| --- | --- |
| [`Scopes.iso`](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Scopes.lean) | Equations and refinements in the existing Isotope `lambdaSSA` institution. Fix opcodes and exits. Capture counts and models are discrete. `written_eq` and `sat` identify the independent scoped semantics at every native model and bound input. |
| [`Typed.iso`](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Institution.lean) | Compare may-outcomes in every environment. Use `Eq` or `(· ≤ ·)`. `map_equate` relabels both written programs. `region_reduct` precomposes each primitive interpretation. `region_mono` transports each positive outcome along a model inclusion. |
| [`Linked.iso`](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Linked.lean) | Equality of entire histories at every input. A sentence keeps its local signature and a link to the interpreting signature. Signature change composes the link, preserving local opcode names. `satisfaction` evaluates both sides in the actual reduct. `Linked.outcomes` projects a local trace equation to may-outcome equality. |

In the typed and linked rooms, arrows of `InstrSig` preserve source and target
types and effects. Models have fixed value and store carriers. Runtime
relations are erased and may return malformed values. Model arrows enlarge
the three primitive relations pointwise. Both comparisons preserve this
whole category and its reduct functor (`model_reduct`). Enlarging a model
can change blocking and equation satisfaction. `Typed.compare` and
`Linked.compare` use the existing equivalence of written type signatures.
The inverse quotes each side. Both sentence round trips hold on classes.
Contexts and ordered exits use normalized types throughout.

```lean
module
import Silmaril.SSA.IndexedLambdaSSA.Nested.Thms

open CategoryTheory Silmaril.SSA.IndexedLambdaSSA
open Silmaril.SSA.IndexedLambdaSSA.Nested

example (p : Profile) :
    Typed.indexed (τ := Silmaril.Ty Unit) (ε := Bool)
      (α := Unit) (σ := Nat) (· ≤ ·) p ≅
      Typed.binary (α := Unit) (σ := Nat) (· ≤ ·) :=
  Typed.iso _ p

example (p : Profile) (e : Institution.RegionEquation p Boundary.sig) :
    (Institution.regionEquations p Boundary.sig).symm
      (Institution.regionEquations p Boundary.sig e) = e :=
  (Institution.regionEquations p Boundary.sig).symm_apply_apply e
```

## Limits and counterexamples

- `Boundary.same_outcomes` and `separated` show that equal outcomes can hide
  different pending opcodes. `no_nominal_reduct` rules out **any** source model
  on the given carriers reflecting trace equality after literally merging two
  opcodes. This explains the local link in the trace institution.
- `Boundary.same_tree` and `different_divergence` give an invalid empty
  elimination and a self-loop with identical weak trees. Only the loop
  diverges operationally. `silence_iff` compares weak no-root endpoints.
  Use `Trace.silent_iff` for actual silent execution.
- Administrative step counts, interleaved threads, the steps inside a
  primitive and external exception handlers are outside this comparison.
  No equivalence of raw spellings, arbitrary reorderings of effects or
  quotient by a categorical equational theory is asserted.

## Reproduce

[Checks](../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Checks.lean)
uses only the public header. The last of three arms activates a capturing
inner graph, calls a primitive and jumps to its parent. A unary switch
returns a binary pair. Other tests cover a productive inner graph with
no outer blocks and an empty switch that can fault or get stuck.

```sh
root=Silmaril.SSA.IndexedLambdaSSA.Nested
make check CHECK_TARGETS="+$root.Thms +$root.Checks"
lake env leanchecker --fresh "$root.Thms"
lake env leanchecker --fresh "$root.Checks"
```
