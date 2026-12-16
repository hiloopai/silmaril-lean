# Validating ordered MLIR effects in SSA

**Neel Krishnaswami** wrote the intrinsic λ_iter, λ_lab, lexical and
ordinary SSA theories, the relation model and their soundness proofs in
*ssa-v2*. The [public notice](../../../NOTICES/KrishnaswamiSSA/README.md)
records revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The earlier λSSA theory is due to Jad Ghalayini and Neel Krishnaswami,
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
The ordered MLIR compiler, comparisons, examples and counterexamples
here are new Silmaril work.

## Can I forward a load after a store?

Yes, for the [initialized MemRef dialect](../../../Silmaril/SSA/MLIR/MemRef/Defs.lean)
when the reference and index agree. Keep the store. The example replaces
the loaded word with the input word and proves equality of the **whole**
buffer transformer for every cell count, index, word and initial buffer.

```lean
import Silmaril.Calculi.MLIRSSA.Ordered.Examples.Thms

open Silmaril.MLIRSSA.Ordered
open Silmaril.MLIRSSA.Ordered.Examples

example (n : Nat) :
    Silmaril.MLIR.MemRef.run (storeLoad n) = Silmaril.MLIR.MemRef.run (forward n) :=
  (memory_satisfaction _ _).1 (forward_validated n)
```

In the [typed blocks](../../../Silmaril/Calculi/MLIRSSA/Ordered/Examples/Defs.lean),
group zero contains the word, reference and index. The store binds
group one even though that group is empty. The load binds group two.
`forward_correct` establishes the source equality using the update of
one cell. `forward_validated` transports it to λ_iter. The example
above shows how to use a target equality in the other direction.

## Run a switch that can fail

The standard buffer has one reference, initialized i64 cells and
`Fin cells` indices. A load cannot fault. For comparison, `writeOnly`
interprets the same opcodes in a diagnostic model that rejects reads.
The generated program is the same for either interpretation.

```lean
import Silmaril.Calculi.MLIRSSA.Ordered.Examples.Thms

open Silmaril.MLIRSSA.Ordered
open Silmaril.MLIRSSA.Ordered.Examples

def observe (j : Fin 3) : Bool × Silmaril.MLIR.MemRef.Word :=
  match eval (writeOnly 1) (lower (branch 1)) (switchInputs j 42 (0 : Fin 1)) ⟨fun _ => 0⟩ with
  | .inl (_, s) => (false, s.cell 0)
  | .inr (_, s) => (true, s.cell 0)

#guard observe 0 == (true, 0)
#guard observe 1 == (true, 42)
#guard observe 2 == (false, 42)
```

Every arm yields zero values. Arm zero skips both operations. Arm one
writes. Arm two writes, then tries to read and discards the result.
The failure keeps the completed write. `branch_skip`, `branch_write`
and `branch_fault` prove the outcomes for arbitrary inputs and buffers.
The [executable checks](../../../Silmaril/Calculi/MLIRSSA/Ordered/Examples/Checks.lean)
also show the extra meta import for running these tests in a Lean module.

## What is translated?

The source is the existing typed
[`Feedback.Code`](../../../Silmaril/SSA/RVSDG/MLIR/Graph/Feedback/Defs.lean).
`Acyclic` admits `yield`, `prim` and nested `choose` with at least
two isolated arms. Entry and result groups can have any finite length.
A model supplies typed primitive functions in `EStateM Fault State`.
The state can include a trace if intermediate events matter.

The [compiler](../../../Silmaril/Calculi/MLIRSSA/Ordered/Defs.lean) produces
a first-order term of type

```text
(locals × state) → (fault × state) + (result tuple × state)
```

The arrow denotes the input and output judgment. Each tuple or scope
has its own base sort. State is a separate product component. At a
binding, `read` gathers the operands, `step` interprets one opcode,
and a case split propagates an error or resumes with the new group
and state. The previous state is discarded on resumption. A switch
uses an indexed coproduct and `SSA.Indexed.Iter.cases` to run exactly
one compiled arm on its parameters and current state. Only the
arm's results and state pass back to the enclosing block. No symbol
stands for a whole body. The generated λ_iter term is pure because
all mutable state is explicit.

Three comparisons anchor the new runner to independent library APIs.

- `run_straight` agrees with `Code.runStraightLine` for fallible steps.
- `eval_state` and `eval_memory` return the original `StateM` result and store.
- `eval_stateless_iff` agrees with `Feedback.Block.Exec` on stateless
  acyclic code, including multiway switches.

## Choose a validation theorem

Import under `Silmaril.Calculi.MLIRSSA.Ordered` and open
`Silmaril.MLIRSSA.Ordered`. All comparisons quantify over the complete
typed input and initial state.

| Import suffix | Use |
| --- | --- |
| [`Thms`](../../../Silmaril/Calculi/MLIRSSA/Ordered/Thms.lean) | `eval_lower` computes the tagged outcome. `satisfaction` and `memory_satisfaction` compare two compiled terms in both directions. |
| [`Native`](../../../Silmaril/Calculi/MLIRSSA/Ordered/Native.lean) | `validate` accepts an `SSA.Eqv` proof after effect subsumption. `returns_iff` and `region_satisfaction` compare all finite λSSA exits under the relational instructions. Label zero carries the tagged outcome. |
| [`Exits.Thms`](../../../Silmaril/Calculi/MLIRSSA/Ordered/Exits/Thms.lean) | `Exits.tree` branches to zero for success or one for failure. `Exits.candidate_iff` checks an independent lexical region, including the region recovered from an ordinary program. `graph_eq_tree` and `graph_satisfaction` use the checked dominance derivation. |
| [`Institution.Thms`](../../../Silmaril/Calculi/MLIRSSA/Ordered/Institution/Thms.lean) | `Institution.validation` is a comorphism for the standard models. `entails_iff` transports consequence with premises. `linked_satisfaction`, `label_satisfaction`, `Exits.linked_tree` and `Exits.linked_graph` test linked equations in the existing Freyd institutions. Import `Exits.Thms` for the last two. |

The institutional comparison fixes the value sorts and uses the existing
RVSDG dialect maps. They may identify opcodes with the same profiles.
`Institution.signatures` induces the intrinsic signature map.
`expansion` and `standard_reduct` express compatibility of the
interpretation with restriction along such a map. The comorphism
uses discrete models on both sides, with arbitrary primitive functions
and fixed meanings for structural wiring. It admits all pure target
terms. The [clients](../../../Silmaril/Calculi/MLIRSSA/Ordered/Checks.lean)
include a native equation and its import into the Freyd semantics.

## Boundaries

- `empty_yields_obstruction` separates a write from a skip on one cell.
  Any translation into [pure MLIR expression blocks](../../projects/compilers/mlir-institutions.md)
  at a common zero-result profile identifies them because the block is
  a function on `Fin 0`. Keeping the state as a result avoids this loss.
- `forward_fails` and `forwarding_not_provable` separate a validated
  memory rewrite from a universally provable binary equation. The
  unrestricted target vocabulary also permits nonstandard wiring
  interpretations. No inverse for arbitrary target programs is claimed.
- `lower`, `eval` and `Exits.tree` are executable. `Exits.graph`
  uses the upstream noncomputable choice of a dominance derivation.
  Native correctness observes finite returns. A source fault is data
  carried to an exit. It is distinct from an ambient λSSA fault or
  the absence of a return.
- Feedback, primitive divergence, nondeterminism, arbitrary region
  invocation policies and parsing MLIR text are outside this compiler.
  The [pure region comparison](ssa-indexed-mlir-regions.md) uses a
  different expression language. An arbitrary SSA candidate is checked
  for its finite exits, without an independent divergence test.

## Reproduce

```sh
m=Silmaril.Calculi.MLIRSSA.Ordered.Checks
lake build --wfail +$m
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```
