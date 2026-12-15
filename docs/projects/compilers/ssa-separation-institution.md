# Concurrent separation logic for Neel Krishnaswami’s SSA calculi

**Neel Krishnaswami** developed λ_lab with assertions, its concurrent
semantics and its release/acquire memory model in *ssa-v2*.
The source pin is `80df7eaef18731316a51ccf036a32b6eb662b033`
(Git tree `f608b75ea0f8c34a7a320e0a0e6316d376f73f3f`).
See the [upstream notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The process semantics, institution, proofs and counter example below are
new Silmaril work. They make no changes to Krishnaswami’s definitions or
claims about the status of his proofs.

## What the proofs establish

Two threads each read a shared counter and then write the value they read
plus one. Without a lock both can read first, losing an update. Under a
mutex, starting with just that cell at value `n`, no reachable prefix
faults, an exit exists, and **every exit** leaves the mutex free and the
cell at `n + 2`.

The proof has two parts. Separation logic establishes safety and the
return of ownership. A stronger invariant on the phases of the two threads
establishes the numerical result. See [the example](../../../Silmaril/SSA/SeparationInstitution/Examples/Thms.lean)
for `Counter.models_assumptions`, `derivation`, `initial`, `no_fault`,
`lost_update`, `locked_run` and `locked_exits`. The same call contract
fails for a raw increment and holds when its name denotes the compound
locked program (`unguarded_fails`, `missing_ownership`, `implemented_call`).

## Direct triples

Import [Thms](../../../Silmaril/SSA/SeparationInstitution/Thms.lean).
Names below are relative to `Silmaril.SSA.SeparationInstitution`.
`Process R S X` has its own control states, a shared state of type `S`
and exits of type `X`. The resource `R` and separating conjunction
`R.sep` come from [Silmaril’s separation logic](../../../Silmaril/Logic/Separation/Laws.lean).
A step or fault sees the whole resource. Assertions about a thread
describe only its part.

Write `*` for `R.sep`. In `m.Triple I P Q`, the shared invariant `I s`
describes resources held in common at shared state `s`. The annotation
`A c` records possible owned parts at control `c`. It contains `P` at
the start and entails `Q x` at each exit `x`. For every compatible frame
`F`, a state in `(A c * F) * I s` cannot fault. **Every** step must reach
`(A c' * F) * I s'`. The next step tests all compatible frames again.
Thus a sibling can change its part between steps.

| Declaration | Guarantee |
| --- | --- |
| `Process.safe_stable`, `safe_iff`, `triple_iff_safe` | The union of stable annotations is stable. Its exact one-step characterization preserves each individual frame. A triple holds precisely when every initial part is safe. |
| `Process.Triple.sound` | No fault at the end of any finite prefix. Each exit satisfies the postcondition with the original frame and the new shared invariant. |
| `Process.Triple.consequence`, `frame`, `seq`, `forkJoin` | Compose local proofs. Fork interleaves a unit-returning child with a parent on the same whole state. Join requires both exits and returns the parent’s result. |
| `Process.atomic_iff` | Exact fault and update obligations for an indivisible instruction. |
| `Mutex.acquire_triple`, `release_iff`, `critical_triple` | Transfer the protected resource from a free mutex to a thread and back. |

For fork, the inactive thread’s annotation becomes part of the active
thread’s frame. Associativity and commutativity allow regrouping at
each step. The split is existential. No cancellation, unique split,
determinism or scheduling assumption is used.

The mutex has one shared bit. Its bank is `L` when free and `emp` when
held. Acquire blocks while held. Release faults while free. For this
protocol `{L} release {emp}` holds **iff** `L * L = ∅`. Otherwise the
thread and the free bank could both own `L`. An exclusive token can be
included in `L`. This condition differs from uniqueness of a split.
A body taking `L * P` to `L * Q` gives a critical section taking `P`
to `Q`.

## Institutional reasoning

- [Presentation.Thms](../../../Silmaril/SSA/SeparationInstitution/Presentation/Thms.lean)
  constructs `institution D : Signature V ⥤ Room` and its bundle `inst D`.
  `D` supplies worlds, resources, code, operators and a judgment.
  A signature map renames assertion atoms and replaces program names by
  terms. `Term.eval_subst`, `Sentence.satisfaction`, `reductFunctor_comp`
  and `entails_map` justify substitution, reduction and composition.
  Model categories are discrete. The world and operators stay fixed under
  signature change.
- `represents` names arbitrary semantic predicates and a program.
  `Model.reduct_namePredicates` recovers every interpretation by reduction.
  `entails_iff_semantic_models` consequently tests institutional consequence
  by direct interpretations, with arbitrary premises. `fromBase` is a
  comorphism from Silmaril’s separation institution. If every resource
  occurs, `fromBase_entails_iff` also reflects consequence.
- [Presentation.Processes](../../../Silmaril/SSA/SeparationInstitution/Presentation/Processes.lean)
  specializes the judgment to processes, for arbitrary shared and exit
  sorts. `satisfies_iff_safe` and `entails_frame` connect satisfaction
  and consequence to the direct rules.
- [MutexLogic.Thms](../../../Silmaril/SSA/SeparationInstitution/MutexLogic/Thms.lean)
  specializes to unit results and the mutex bit. `Derives` admits
  hypotheses, base entailment, consequence, frame, sequencing, fork/join,
  acquire and release. `Derives.critical` is derived. `Derives.sound`
  and `sound_run` give semantic consequence and operational safety in
  every model of the premises. `Derives.map` transports proofs even when
  a name is implemented by compound code. `conservative` reflects base
  consequence without extra hypotheses.

## Source correspondence and limits

The Markdown paths below are relative to the pinned source’s `notes/`
(Git tree `43827986279683deda31840d282da8ceae14231f`). The Lean paths
are relative to `lean/SSA/`.

| Krishnaswami’s notes and Lean API | Scope here |
| --- | --- |
| `lab-assertions.md` §§2, 5–7, `lab-assertions-theory.md` §7 | Preconditions and exit-indexed postconditions. Substitution of program names with model pullback. No substitution through λ_lab binders or preservation of source equations and effects is claimed. |
| `lab-assertions-par.md` §§6–8, 10.8 and `concurrent/model.md` §§5.7–5.8 | Partial safety under changing frames, with a state-indexed shared invariant. The closest direct source judgment is `SSA.Machine.Safe` in `Par/Safe.lean`. |
| `concurrent/syntax.md` §§3.11–3.12, `concurrent/proofs-safety.md` K3–K5 | Structured fork/join corresponds to the derived `par` pattern. There is one static mutex. No named handles, detach, dynamic locks, fractions or obligation levels are modeled. |
| `concurrent/model.md` §§5.10–5.12, `concurrent/lean.md` | A source-specific interpretation can use `SafeD` or `SSA.Ref.CValidReg` directly. The generic presentation imposes no soundness laws on a supplied judgment. |
| `lab-assertions-par.md` §9, `Model/RAModel.lean`, `Model/RALock.lean` | For a release/acquire interpretation, use `SSA.RA.WStore` with its well-formed joins and retain view transfer at synchronization. The counter uses ordinary partial stores. |

For a λ_lab interpretation, fix a signature, context and label sort.
Index worlds by interpretations and environments, name the actual code,
and use the label values as exits. The algebra in `SSA.SepAlg` supplies
the join and unit for `Resource`. The converse associativity direction
follows by commutativity, and the unit equivalence by functionality.
Nominal support, fresh names, stop postconditions and token ownership
must remain in the source judgment. Connecting it to `Process.Triple`
would require a separate proof respecting those indices. No such
equivalence, RA specialization, or soundness theorem for the full
λ_lab calculus is asserted here.

Blocking and divergence are allowed. The generic rules establish no
progress, fairness, absence of deadlock, contextual equivalence or
completeness. An initial composition must exist for a run theorem to
apply. The counter proves existence explicitly.

## References and checks

The stepwise safety argument follows the approach credited in
Krishnaswami’s `lab-assertions-par.md` §10.8 to [Viktor Vafeiadis, *Concurrent Separation
Logic and Operational Semantics* (2011)](https://doi.org/10.1016/j.entcs.2011.09.029).
For institutions see [Goguen and Burstall (1992)](https://doi.org/10.1145/147508.147524)
and [Silmaril’s borrowing theorem](../../../Silmaril/Logic/Institution/Borrowing.lean).
The bibliography and design decisions in `lab-assertions-fork.md` distinguish the
work on storable locks, Nola and weak memory. No third-party paper assets
or upstream proofs are included here.

From the repository root with the pinned toolchain and dependencies, run

```sh
lake --wfail build +Silmaril.SSA.SeparationInstitution.Examples.Thms
lake env leanchecker --fresh Silmaril.SSA.SeparationInstitution.Examples.Thms
bash scripts/check-layout.sh
```
