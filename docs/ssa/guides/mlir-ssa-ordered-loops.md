# Validate an ordered MLIR loop in SSA

**Neel Krishnaswami** wrote the λ_iter, λ_lab, lexical and ordinary
SSA theories, the relation model and the reachability proofs in
*ssa-v2*. The [public notice](../../../NOTICES/KrishnaswamiSSA/README.md)
records revision `80df7eaef18731316a51ccf036a32b6eb662b033`.
The earlier λSSA theory is due to Jad Ghalayini and Neel Krishnaswami,
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
This compiler, its comparisons and the array example are new Silmaril
extensions of [ordered MLIR validation](mlir-ssa-ordered-effects.md).

## Try a descending array fill

The typed [example](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Fill/Defs.lean)
writes the input word to cells `i, i - 1, …, 0`. Each activation runs
the public `memref.store` instruction, then a new latch instruction
that either stops, restarts with a smaller index, or reports a fault.
The loop yields zero SSA values. Its final buffer is observable.

```lean
import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Fill.Thms

open Silmaril.MLIRSSA.Ordered.Loops
open Silmaril.MLIR.MemRef (Word Buffer)

def contents (s : Buffer 4) : List Word := List.ofFn s.cell

def testFill (fault : Bool) (budget : Nat) : String × List Word :=
  let m := Fill.model 4 (fun i => fault && i == 1)
  match drive (tick m (Fill.body 4)) budget (Fill.start 7 (2 : Fin 4) ⟨fun _ => 0⟩) with
  | .inr (_, s) => ("suspended", contents s)
  | .inl (.inr (_, s)) => ("ok", contents s)
  | .inl (.inl (_, s)) => ("fault", contents s)

#guard testFill false 2 == ("suspended", [0, 7, 7, 0])
#guard testFill false 3 == ("ok", [7, 7, 7, 0])
#guard testFill true 3 == ("fault", [0, 7, 7, 0])
```

A suspended run retains the carry and store for resumption. A fault
ends the run. The diagnostic belongs to the latch. The standard
[MemRef model](../../../Silmaril/SSA/MLIR/MemRef/Defs.lean) has one
initialized buffer of i64 words and in-bounds indices.

The [proof](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Fill/Thms.lean)
covers every valid starting index in every nonempty buffer. It specifies
every cell, including those above the starting index. There is no
valid index into a zero-cell buffer.

```lean
import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Fill.Thms

open Silmaril.MLIRSSA.Ordered.Loops
open Silmaril.MLIR.MemRef (Word Buffer)
open Silmaril.MLIRSSA.Ordered.Examples (inputs)

example {n : Nat} (w : Word) (i : Fin (n + 1)) (s : Buffer (n + 1)) :
    (interpretation (deterministic (Fill.clean _))).interp (lower (Fill.code _))
      (.unit, (inputs w i, s)) = {Sum.inr (.nil, Fill.filled w i s)} :=
  Fill.lower_fill w i s
```

`Fill.lower_fault` turns a finite fault witness into an exact target
result, including the committed writes. The
[checks](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Fill/Checks.lean)
prove the two-write fault case for every word and initial buffer.

## The loop contract

The compiler accepts the existing
[`Feedback.Code`](../../../Silmaril/SSA/RVSDG/MLIR/Graph/Feedback/Defs.lean)
with arbitrary nesting of `prim`, `choose` and `feedback` before a
`yield`. A feedback body runs **at least once**. It receives one fresh
group of carried values and the current state. Its first result is a
two-way selector. Selector zero exits with the updated carry and
resumes the enclosing block. Selector one restarts with the updated
carry. A fault bypasses the rest of the block and retains its
diagnostic and state. Choices run only the selected arm.

The [model](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Defs.lean)
allows each primitive a set of possible successes and faults. The
empty set allows a disabled primitive. Include a trace in the state
when intermediate events must be observable. `deterministic` embeds
the earlier fallible state transformers as singleton relations.

The [executable compiler](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Syntax.lean)
uses an effect instruction for each source opcode and λ_iter's
`iter` for each feedback node. Loop bodies and continuations are
translated as syntax. State travels with the tuple on every backedge
and with either outcome on exit. The relation model observes every
finite result. Its set of outcomes need not be computable.

## Which proof do I need?

Import `Silmaril.Calculi.MLIRSSA.Ordered.Loops.Thms` and open
`Silmaril.MLIRSSA.Ordered.Loops`.

| Goal | API and scope |
| --- | --- |
| Compare a reference with independent λ_iter code | `candidate_iff` compares the whole finite outcome set at every input and initial state. `satisfaction` works in both directions for two compiled blocks. `validate` accepts a syntactic equation. |
| Replace a loop body locally | [`replace_body`](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Validation.lean) requires an invariant containing the seed, closed under backedges, and equality of one-activation transitions on that invariant. `agree_on` also compares productive infinite restarts. |
| Prove conditional exit | [`finite_of_rank`](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Control/Thms.lean) requires progress and a strictly decreasing natural rank on invariant-preserving backedges. It gives some finite exit, possibly a fault, and excludes infinite completed restarts. |
| Validate a particular terminating execution | `tick` uses the earlier acyclic runner for one deterministic activation. `drive_add` permits resumption. `reach_drive` is complete over all finite budgets. `feedback_of_drive` determines the result before a possibly cyclic continuation. |
| Check existing runner compatibility | `acyclic_lower` compares the two compilers. `stateless_iff` and `stateless_productive` agree with the independent MLIR finite-return and infinite-restart definitions at every nesting depth. |
| Use native λSSA | `returns_iff` characterizes all finite exits under the relational instructions. Both outcomes are tagged values at label zero. `region_satisfaction` reflects and preserves finite equality. |

For two control-flow exits import
[`Silmaril.Calculi.MLIRSSA.Ordered.Loops.Exits.Thms`](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Exits/Thms.lean).
`Exits.tree` sends success to label zero and faults to label one.
`Exits.candidate_iff` applies to an independent lexical region or to
`p.der.reg p.prog` from a checked ordinary program. `Exits.graph` uses
Krishnaswami's noncomputable choice of dominance evidence.
`Exits.graph_satisfaction` compares the recovered regions.

## What an empty result means

An empty finite relation alone says nothing about the cause.
[Two typed loops](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Boundary/Thms.lean)
have equal empty denotations in the same model. One blocks immediately.
The other takes infinitely many backedges. `productive_iff` instead
compares positive witnesses of infinitely many **completed** activations.
A loop that stays inside an inner body may produce no outer backedge.
With nondeterminism, one terminating path does not guarantee that all
paths terminate.

These comparisons concern typed grouped MLIR and the specified
interpretations. They do not certify the frontend, parsing, importing
arbitrary CFGs, textual MLIR emission or execution by an external
runtime. The feedback convention differs from a pre-tested while
loop. There is no claim of equivalence for unrestricted institutions,
arbitrary target models, or native ambient faults and divergence.

## Reproduce

```sh
m=Silmaril.Calculi.MLIRSSA.Ordered.Loops.Checks
lake build --wfail +$m
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```
