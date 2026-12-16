# Validate an MLIR loop that may never return

**Neel Krishnaswami** wrote the λ_iter syntax, soundness proof, action
trees, iteration laws and run systems in *ssa-v2*. The
[public notice](../../../NOTICES/KrishnaswamiSSA/README.md) records
revision `80df7eaef18731316a51ccf036a32b6eb662b033`. The earlier λSSA
theory is due to Jad Ghalayini and Neel Krishnaswami,
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
The MLIR stack machine, trace comparisons and examples below are new
Silmaril work on the [ordered loop compiler](mlir-ssa-ordered-loops.md).

The finite relation says which executions can return or fault. An
empty set cannot tell you whether a request blocked, control ran
forever without another effect, or effects continued forever.
`Traces.lower_iff` distinguishes all three for the existing compiler,
even inside nested loop bodies.

## Inspect a write that produces no SSA values

The following program takes a selector, an i64 word, a reference and a
valid index. Each activation stores the word in the same cell. Selector
zero exits after one store. Selector one keeps the entire carry and
restarts. Sample the incoming cell at each request.

```lean
import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Examples.Thms

open Silmaril.MLIRSSA.Ordered (memory)
open Silmaril.MLIRSSA.Ordered.Loops.Traces
open Silmaril.MLIR.MemRef (Word Buffer)

def sample : Nat → Config (Stores.model 3) [] → List Word
  | 0, _ => []
  | n + 1, q =>
      match poll 8 q with
      | .inl (.ask a k) =>
          let before : Buffer 3 := a.2.2
          before.cell 1 :: sample n (k (respond (memory 3) a))
      | _ => []

def cellTrace (i : Fin 2) :=
  sample 4 (start (Stores.model 3) (Stores.code 3) (Stores.input i 9 1) ⟨fun _ => 0⟩)

#guard cellTrace 1 == [0, 9, 9, 9]
#guard cellTrace 0 == [0]
```

The sampler stops on return or suspension. In a general client, resume
`.inr q'` by polling `q'`. `poll_add` proves that splitting the budget
does not change the result. The budget counts calls to `advance`, including
the call that discovers a request or return. `poll` never answers a request
on its own. `step_of_poll` certifies a reply in `allowed M a`. For embedded
deterministic models, `allowed_deterministic` gives the unique reply
`respond m a`.

## Prove what happens after every write

A finite sample cannot establish an infinite execution. The proof below
specifies the **only** complete target observation, including the incoming
and outgoing buffer at every step. The second example specifies the
exact store and latch trace when the latch faults immediately.

```lean
import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Examples.Thms

open Silmaril.MLIRSSA.Ordered.Loops
open Silmaril.MLIRSSA.Ordered.Loops.Traces
open Silmaril.MLIRSSA.Ordered.Examples (inputs)
open Silmaril.MLIR.MemRef (Word Buffer)

example {n : Nat} (w : Word) (i : Fin n) (s : Buffer n) (o : Observation (Stores.model n) []) :
    treeObserves (target (Stores.model n) (lower (Stores.code n)) (Stores.input 1 w i) s) o ↔
      o = .forever (Stores.writes w i s) :=
  deterministic_iff (Stores.repeated w i s) o

example {n : Nat} (w : Word) (i : Fin n) (s : Buffer n) (o : Observation (Stores.faulty n) []) :
    treeObserves (target (Stores.faulty n) (lower (Fill.code n)) (inputs w i) s) o ↔
      o = .after (Stores.faultTrace w i s) (.returned (.inl (i, Fill.put w i s))) :=
  deterministic_iff (Stores.fault w i s) o
```

See the [typed programs](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Traces/Examples/Defs.lean)
and [their theorems](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Traces/Examples/Thms.lean).
The public MemRef dialect has a single initialized buffer and in-bounds
indices. The fallible latch is a separate operation from the array-fill
example. A tagged fault keeps the changed store and bypasses the remaining
source block.

## Choose the observation

Import `Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Thms`. The
declarations below are in `Silmaril.MLIRSSA.Ordered.Loops.Traces`.
One event pairs a request with an admitted reply. The request contains
the opcode, ordered operands and store. The reply contains either the
ordered results or a diagnostic, together with the updated store.

| Observation | Meaning |
| --- | --- |
| `.after es (.returned (.inr (ys, s)))` | The completed events in `es` lead to results `ys` and store `s`. |
| `.after es (.returned (.inl (err, s)))` | The result is a tagged fault. A compiled primitive's fault reply is itself an event in `es`. |
| `.after es (.blocked a)` | The next request `a` has no admitted reply. It is recorded separately from the completed events. |
| `.after es .silent` | After `es` the machine takes infinitely many internal steps. |
| `.forever events` | One infinite execution realizes the entire specified stream of admitted requests and replies. |

These are **possible** observations. With nondeterminism, different paths
may return, block or diverge from the same input. `exists_observation`
gives at least one maximal observation. `observation_unique` needs only
that each reply set has at most one element. There is no assumption of
termination, fairness or finite branching in the comparison.

## Which theorem should I use?

| Question | API |
| --- | --- |
| Does the compiler preserve and reflect a specific observation? | [`lower_iff`](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Traces/Correspondence.lean) works at each input. `path_iff` also identifies residuals at any feasible finite prefix. |
| Can I check independently generated λ_iter code? | `candidate_iff` compares all observations with the compiled reference. `satisfaction` compares two source programs. `validate` accepts a syntactic λ_iter equation as a sufficient certificate. |
| Can the raw machine keep stepping? | [`lower_div_iff`](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Traces/Divergence.lean) equates target divergence with an infinite sequence of actual `Moves`. `infinite_iff` gives the silent-tail and infinite-event cases. |
| How does this relate to finite validation? | [`project_interp`](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Traces/Thms.lean) recovers the relational interpretation of every λ_iter term in this signature. `run_iff` recovers the MLIR relation. `finite_of_traces` projects a trace comparison. |

The converse of `finite_of_traces` fails. `Boundary.finite_eq` equates
the two old loop denotations. `Restart.blocked`, `Restart.restarts` and
`Restart.distinguished` separate them in the very same model.
`Nested.lower_bot` witnesses a different behavior. Selector one enters
the outer body once and stays in the inner loop forever.
`Nested.no_outer_transition` proves that the outer activation has
**no** completed exit or restart. Selector zero exits both loops.

## Why the comparison works

- The [machine](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Traces/Machine.lean)
  runs the public grouped `Feedback.Code` directly with a typed stack
  of pending blocks and loop bodies. Each isolated switch runs its
  selected arm. Feedback always enters the body at least once.
- The [target](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Traces/Defs.lean)
  uses the existing [free interpretation](../../../Silmaril/SSA/ExpressionReflection/Model/Defs.lean)
  of actual `SSA.Tm` terms. It uses Krishnaswami's `Iter/Sem`, `Tree/Basic`
  and `Tree/Dagger` from *ssa-v2*, theory §§2.2–2.4. The free tree exposes
  every possible reply. The labelled transition system follows only
  replies admitted by the chosen primitive relation.
- `compile_tree` proves equality of open trees in any ambient context.
  [`node_iff`, `ret_iff` and `silent_iff`](../../../Silmaril/Calculi/MLIRSSA/Ordered/Loops/Traces/Heads.lean)
  connect the independent machine to those trees. Leastness of tree
  iteration ensures that an observable root is reached after finitely
  many silent control steps. Bottom corresponds to an actual infinite
  silent path.
- `bisimulation` uses CSLib's labelled systems after hiding finite silent
  steps. Endings are compared separately because a disabled request,
  a return and bottom all have no labelled successor. Infinite streams
  use CSLib's `OmegaExecution`. The unlabelled divergence test uses
  Krishnaswami's `Run/Sys` with no environment moves.

## Scope

The result covers every constructor and nesting depth of the grouped
source language with the ordered signature of `Loops.sig`. The
comparison hides the number of silent steps. Effects are atomic
relations. A primitive that never supplies a reply is disabled in
this model. Nontermination *inside* a primitive would need additional
semantics. Faults are explicit data throughout. A separately written
target candidate can inspect or discard a fault reply.

The MLIR control step and bounded polling are executable. The open tree
interpretation and general observation predicates are mathematical.
These results do not verify a parser, a frontend, arbitrary CFGs, an
external runtime, or a cost or concurrency model. There is no equivalence
claim for arbitrary dialects, target interpretations or institutions.

## Reproduce

```sh
m=Silmaril.Calculi.MLIRSSA.Ordered.Loops.Traces.Checks
lake build --wfail +$m
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```
