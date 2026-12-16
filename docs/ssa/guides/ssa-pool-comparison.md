# Uniformity of concurrent SSA iteration

**Neel Krishnaswami** designed the concurrent calculus and proved the
comparison and label rules in *ssa-v2*. See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and the [source correspondence](#source-correspondence) below.
The [counterexample](ssa-pool-uniformity.md) and its application here
are new Silmaril work.

## Which observations transfer?

Consider safe loops with bodies `c` and `c'` and a supported map `τ`
from the first state space to the second. At an admissible entry `a`,
compare the following rounds.

- **L** runs `c a`, then applies `τ` to the next state if the round
  continues. Exits are unchanged. This is `Tree.bind (c a) (Tree.rmap τ)`.
- **R** runs `c' (τ a)`.

The order is inclusion of pool observations beside every named environment,
with safety on both sides. The premise compares L and R at **every**
supported entry and owned part of the first invariant.

| Round premise | Loop conclusion | Extra hypotheses |
| --- | --- | --- |
| L ≤ R | `dagger c a` is included in `dagger c' (τ a)` for termination and finite coverage | None |
| R ≤ L | `dagger c' (τ a)` is included in `dagger c a` for all four observations | None |
| L ≤ R | `dagger c a` is included in `dagger c' (τ a)` for all four observations | Supported first invariant, read with `namesPost`, and `KeepsNames` |
| L ≃ R | Both finite observations agree. All four agree under the forward hypotheses. | As above |

All rows require `UnifHyp`. This includes W1 for the resource algebra,
persistence of all machine actions, equivariance, no invention, an
equivariant interpretation of formulas, and invariant preservation.
The invariants grow with the known names. Both bodies and the map
have support in the fixed parameters `sd`. The two infinite observations
are divergence at a given environment state and the existence of a run
with infinitely many marked moves.

`KeepsNames sd J₀ τ` means that for each `(a, p) ∈ J₀`,
`supp a ⊆ sd ∪ supp (τ a) ∪ supp p`. Thus the map may discard a name
that remains in the parameters or the owned part. The new
`keepsNames_fst_iff` gives the exact condition for discarding the
second field of a pair. A supported left inverse also suffices.

For finite runs the proof uses bounded rounds. For infinite runs it
compares two maps into a common result type. `Env.guess` resumes the
first loop at a state compatible with the result and its returned part.
Name retention makes this an admissible named environment. In reverse
inclusion the map of the loop being resumed is the identity, so no
condition on the names discarded by `τ` is needed. The gate at the round
boundary keeps track of progress. The proof does not infer an infinite
run from arbitrarily long finite runs.

## Public imports

Under `Silmaril.SSA.PoolTraces.Comparison`, use the following headers.

| Header | Main declarations |
| --- | --- |
| [Finite.Thms](../../../Silmaril/SSA/PoolTraces/Comparison/Finite/Thms.lean) | `SSA.Tree.rmap`, `SSA.Pool.UnifHyp`, `Le.rounds_unif`, `Le.rounds_unif'`, `showsFin_unif`, `showsFin_unif'`, `showsFin_unif_equiv` |
| [Choice.Thms](../../../Silmaril/SSA/PoolTraces/Comparison/Choice/Thms.lean) | `SSA.Sys.AgreeM`, `SSA.Sys.XLe`, `SSA.Pool.Env.guess`, `Env.Named.guess`, `gate_sim_rel`, `guess_agree`, `BRel.take` |
| [Thms](../../../Silmaril/SSA/PoolTraces/Comparison/Thms.lean) | `SSA.Pool.MappedLoopHyp`, `infs_loop`, `divAt_loop`, `KeepsNames`, `Le.unif'`, `Le.unif`, `Equiv.unif` |
| [Revised.Thms](../../../Silmaril/SSA/PoolTraces/Comparison/Revised/Thms.lean) | `SSA.Pool.UnifHypRev`, `LeRev.unif'`, `LeRev.unif`, `EquivRev.unif`, revised round and finite observation theorems |
| [Labels.Thms](../../../Silmaril/SSA/PoolTraces/Comparison/Labels/Thms.lean) | `SSA.Ref.CTm.KeepsNames`, `EqSem.UnifN`, `EqSem.pool_unifN`, `CEqLab.fixUnifN`, `CEqLab.fixUnif_pool` |
| [Labels.Revised.Thms](../../../Silmaril/SSA/PoolTraces/Comparison/Labels/Revised/Thms.lean) | `SSA.Ref.EqSemRev.Unif.unifN`, `EqSemRev.pool_unifN`, `CEqLabRev.fixUnifN`, `CEqLabRev.fixUnif_pool` |
| [Examples.Thms](../../../Silmaril/SSA/PoolTraces/Comparison/Examples/Thms.lean) | `SSA.Pool.PoolTraces.Uniformity.hypotheses`, `hypothesesRev`, `notKeepsNames`, `finiteAgreement`, `reverseLe`, `strictRev` |

The label rule assumes validity of the terms, the equation for the
bodies, purity of the label map and `CTm.KeepsNames`. The latter holds
when the parts of the assertion cover the names or the map has a pure
left inverse. The model hypotheses include `LocalAct` for the **base**
machine. They imply persistence for the machine of threads.

## Sharpness and limits

In the example, `hypotheses` and `hypothesesRev` supply all the machine
and invariant hypotheses. The bodies satisfy the full square. Both
finite observations agree and reverse inclusion holds everywhere.
At the initial entry forward inclusion fails for divergence. The
example refutes the unrestricted forward theorem under persistence.
It does not separately refute preservation of marked infinite runs,
nor does it refute unrestricted uniformity of typed label terms.

## Source correspondence

The pool order and operations come from revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See
`notes/concurrent/equations.md` §4.6 (`fix-unif`) and
`notes/concurrent/proofs-pools.md` (P4). The following later proofs by
Krishnaswami are adapted here with permission. The three source commits
also credit Claude Fable 5.2.

| Revision | Files under `lean/SSA/Thread/` | Adaptation |
| --- | --- | --- |
| `80af2fe13a635dcfe2aaed09ec869b06abf3b19f` | `PoolUnif.lean` | Finite comparison and cutoff proofs |
| `a71b579832bf8f7b353cd4e1b8583e1b9f59672a` | `PoolGuess.lean`, `PoolLoopCong4.lean`, `PoolLoopCong5.lean`, `PoolLoopCong6.lean`, `PoolUnif2.lean` | Choice of continuation, comparison of related states, both infinite observations and both directions of uniformity |
| `8d5fdbb09a099ed47c9c1ea9c8b8d451248764c4` | `PoolUnifEq.lean` | Restricted semantic and label rules |

Silmaril keeps the original imports and statements intact. The later
generalization of `LoopHyp` is named `MappedLoopHyp`. The adapter
`MappedLoopHyp.same` takes the pinned `LoopHyp` as input. We reuse
the existing steps, gates, congruence for identical state spaces and
`Move.cont_out`. The choice proof needs no second definition of
`Known.supp_whole`.

The main comparison uses pinned safety. The new transport proof uses
`SafeDRev.toPinned` for the premise, keeps the original observations,
and establishes revised safety of both iterations directly. It needs
no blanket precision assumption on formulas. The label specializations
share the [purity predicate](../../../Silmaril/SSA/KrishnaswamiRevised/Conc/TermPure/Defs.lean).
The original and [revised](ssa-krishnaswami-revised.md) semantic judgments
remain distinct. The projection criterion and strict refinement
example are new proofs.

## Verification

```sh
lake build --wfail +Silmaril.SSA.PoolTraces.Comparison.Labels.Revised.Thms +Silmaril.SSA.PoolTraces.Comparison.Examples.Thms
```

For kernel replay, use the repository's [driver](../../../tools/compiler-explorer/Replay.lean)
in a separate process for each module. This replays each module's declarations
over its compiled imports.

```sh
git ls-files 'Silmaril/SSA/PoolTraces/Comparison/*.lean' 'Silmaril/Proofs/SSA/PoolTraces/Comparison/*.lean' |
  sed -e 's/\.lean$//' -e 's|/|.|g' |
  LEAN_NUM_THREADS=1 lake env xargs -I% env SILMARIL_REPLAY_MODULE=% lean tools/compiler-explorer/Replay.lean
```

After importing the two headers, inspect transitive dependencies with
`#print axioms SSA.Pool.Le.unif'`, `#print axioms SSA.Pool.Equiv.unif`,
`#print axioms SSA.Ref.CEqLabRev.fixUnif_pool` and
`#print axioms SSA.Pool.PoolTraces.Uniformity.strictRev`.
