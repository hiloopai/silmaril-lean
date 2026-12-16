# Neel Krishnaswami’s revised SSA calculus

**Neel Krishnaswami** wrote the revised definitions and proofs in *ssa-v2*
through `dc2923236a7349a66e9b3a9670d6590f23c112b5`. The Git tree for
`lean/` is `74a0f7494e28988cb695f7de7da3f266e2967536`. Silmaril publishes
this adaptation with his permission. See the [original guide](ssa-krishnaswami.md)
for third-party references and the [notice](../../../NOTICES/KrishnaswamiSSA/README.md)
for the original source revision, `80df7eaef18731316a51ccf036a32b6eb662b033`.

Use the [extensions](ssa-krishnaswami-extensions.md) to apply later
results directly to the pinned judgments. The revised topics below use the
later definitions. Both sets of theorems can be imported in the same file.
See the [source ledger](../ssa-v2/corrections.md) for the original
sequence of changes.

## Names and imports

Import `Silmaril.SSA.KrishnaswamiRevised.Thms` for the complete
development at this revision. The [umbrella](../../../Silmaril/SSA/KrishnaswamiRevised/Thms.lean)
includes all 507 source topics, including the three `Thread.PoolUnbridge*`
topics outside the later source umbrella. The root `Silmaril` still
imports the pinned calculus.

To choose a single import for `lean/SSA/X/Y.lean` use the first applicable
row below.

| Source topics | Import |
| --- | --- |
| 174 listed individually in the revised umbrella | `Silmaril.SSA.KrishnaswamiRevised.X.Y.Thms` |
| `Thread.PoolLawAhead`, `Thread.PoolThSet`, `Thread.PoolUnbridge`, `Thread.PoolUnbridgeRun` | `Silmaril.SSA.KrishnaswamiExtensions.X.Y.Thms` |
| 329 other topics | `Silmaril.SSA.Krishnaswami.X.Y.Thms` |

Revised headers publicly import the shared declarations. Names remain in
`SSA`. Changed names use `Rev` at the first component that must be
distinguished. For example, `SSA.Machine.TEqRev.trans` concerns the revised
predicate. `SSA.Machine.Bisim.tEqRev` starts from the shared definition of
bisimulation. The original `TEq.trans` and `Bisim.tEq` keep their original
types. Source comments may use Krishnaswami’s original spellings.

Of 14,713 public source-associated names, 12,021 reuse existing declarations.
Of the 2,692 names in the revised topics, 2,640 require a distinct spelling.
New names such as `SSA.Std.arr_eta` keep their spelling where available.
Silmaril’s `Compatibility` topics contain **new proofs** comparing the
revisions. They have no counterpart in the source.

## Release safety and thread equality

In `Thread.Parts` and `Thread.PartsTot`, the partial and total safety
clauses require precision of the held cell’s formula at release
(`3381576`). This determines which resource belongs to the lock. From
`4cd36aa` onward, equality at a type can use this fact at the node
without assuming that unrelated lock cells have precise formulas.
See (G5) in `notes/concurrent/theorems.md`.

| Header under `Thread` | Results in `SSA.Machine` |
| --- | --- |
| `TEqRefl` | `SafeDFRev.gives`, `Bisim.tEqRev`, `TEqRev.refl` |
| `TEqTrans`, `TEqFrame` | `TEqRev.trans`, `TEqRev.frame` |
| `PiSafeTEq` | `PiSafeRev.of_teq` |
| `TEqUnif` | `TEqRev.unif` |

Loop uniformity retains the support and invariance hypotheses, safety
at both invariants and the equation on entries of the first body.
`Thread.PoolUnbridgeOrder` exports `SSA.Pool.equiv_thrF_iffRev` for
embedded trees at a token-free part with both sides safe to return (P9).
The pool step relation and raw observations are shared. In
`Thread.PoolLawDetach`, `SSA.Pool.EquivSRev.detach_past` uses the
revised safety clause directly, including at release.

### New Silmaril proofs comparing the two revisions

Import `Silmaril.SSA.KrishnaswamiRevised.Compatibility.Safety.Thms`.

- `SSA.Machine.SafeDRev.toPinned`, `SafeDTORev.toPinned`,
  `SafeDTotRev.toPinned` and `TEqRev.toPinned` transfer results to the
  original predicates. The ordinal bound and postconditions are unchanged.
- Each predicate has an `iff_pinned` theorem if all formulas are precise.
  The more local `iff_pinned_of_locksPrecise` asks for precision of
  the locks in the initial part and in parts satisfying a formula.
  For thread equality this local version also requires W1 and no invention
  of names.
- `SSA.Machine.releaseThenStop_separates_safety` exhibits a full held
  lock with an imprecise formula. Releasing it and stopping satisfies both
  original safety judgments and fails both revised ones.
  `SSA.Machine.releaseThenStop_separates_tEq` separates self-equality
  under W1.

## Label subtyping and empty domains

At `c3aee88`, effects need comparison only at exits with an admissible
state. See `Run.Holds` for `SSA.Machine.HoldsL.conseq_on`,
`Ref.Assn` for `SSA.Ref.LTyR.SubRev` and `Ref.Judge` for
`SSA.Ref.SubDRev.bot` and `SubDRev.sound`. The arrow rule for an
impossible target precondition admits arbitrary effects. The sequential
and spawning systems use the revised subtyping rules in `Ref.Sound`
and `Ref.Spawn`.

Silmaril added the following proofs in
`Silmaril.SSA.KrishnaswamiRevised.Compatibility.Subtyping.Thms`.
Names below are under `SSA.Ref`.

- `Der.toRevised` and `DerS.toRevised` translate pinned derivations of
  the **same judgment**. `SubD.toRevised` embeds pinned subtyping proofs.
- `SubDRev.iff_subRev` proves completeness and soundness for the label
  rules. Entailment of assertions remains a semantic premise. One
  satisfiable input per target arrow suffices for `SubDRev.toPinned`.
- `SubDRev.strict` distinguishes the two relations at a unit arrow with
  an impossible target. `SubD.incomplete_zero` shows the original
  subtyping rules are incomplete at the empty argument type.

This completeness result concerns label subtyping. Completeness of the
whole calculus with assertions remains open.

## Concurrent derivations and models

Numbers refer to `notes/concurrent/{syntax,equations,theorems}.md`.
The four new rules in `Conc.Rules` are constructors of `SSA.Ref.CDerRev`.
`Conc.MetaRules` uses the same derivation generators as the pin.
`CRuleRev`, `CDerOnRev` and `CStepRev` have the revised set of 120 rules.

- `eqMeet` and `eqExLab` give equations at intersections and existential
  label types.
- `fixUnif` relates two fixpoints through a pure label map and a commuting
  equation for the bodies. See `Conc.TermPure`, `Conc.EqUnif` and
  `Conc.EqTEqUnif`.
- `det` turns refinement by ghost choice into equality. It requires
  nonblocking on both sides and determinism and totality on the right.

| Header | Result under `SSA` | Scope |
| --- | --- | --- |
| `Conc.Sound` | `Ref.CDerOnRev.sound` | Joint typing and equational soundness for the enabled rules and validated interpretations |
| `Conc.EqTEqDetLe`, `Conc.EqTEqUnif` | `Ref.EqSemRev.ofTEq_detSound`, `Ref.EqSemRev.ofTEq_unif` | Proofs of the two new semantic conditions for equality at a type |
| `Std.EqTEqEff` | `Std.CEqRev.sound_std_teq` | All rules of the standard interpretation with the thread and lock laws disabled |
| `Std.MetaComm` | `Std.arr_eta`, `Std.arr_eta_invRev` | Arrow η typing in both directions for `CRuleRev.NoRoInv` (S7) |
| `Std.MetaBeta`, `Std.MetaRewrite` | `Std.eff_leEnvRev`, `Std.eff_wkBoundRev`, `Std.eff_threadCongrRev` | Environment dependence of the order (F6), bounds under weakening (F10), and congruence of thread generators (F4) in the standard model |
| `Std.Example`, `Std.ExampleLock`, `Std.EqExample` | `Std.prog1_derRev`, `Std.prog2_derRev`, `Std.prog3_eqRev` | Revised heap and lock typings and the program equation |
| `Std.EqPoolRoCut` | `Std.prog3_pool_provedRev` | Pool equivalence for the program equation |

The generic soundness proof retains equivariance, no invention, W1, W2,
locality, specification validity and sound generators. In the standard
typed model, `Std.keepsEff_teqEqRev`, `Std.detSound_teqEq` and
`Std.unif_teqEq` discharge effect transfer, determinism and uniformity.
For pool equality, `Std.CEqRev.sound_std_inner_noEqEffect` uses
`CRuleRev.NoDet`, excluding **all three** rule families.
`CRuleRev.NoRoInv` excludes read-only inversion and both effect-transfer
rules. Check the restriction in the signature even where an older
theorem name mentions only effect transfer.

### Thread and lock laws (L2)

In `Thread.PoolLawGoals`, the eleven theorems named
`SSA.Ref.poolLaw_<field>Rev` prove the following fields of
`SSA.Ref.PoolThreadLawsRev`.

| Family | Fields |
| --- | --- |
| Lock and join | `newlockDestroy`, `acquireAcquire`, `acquireRelease`, `joinJoin` |
| Detach | `detachJoin`, `detachDetach`, `detachFork`, `detachNewlock`, `detachAcquire`, `detachRelease`, `detachDestroy` |

`poolLaw_detachReleaseRev` uses the precision in revised safety.
`newlockDestroy` and `acquireRelease` require equivariance and W1.
The four fields `forkJoin`, `forkFork`, `forkFirst` and `forkPast`
have no individual proofs in the source at this revision. `Std.CEqRev.sound_std_of_thr` requires
all fifteen, plus effect transfer, determinism and uniformity of pool
equality where the corresponding rules are enabled. The general
unbounded case of (P7), closed-program effect claims (T5) and ghost
erasure (S12) are also outside the results here.

### New Silmaril proofs about concurrent judgments

Import `Silmaril.SSA.KrishnaswamiRevised.Compatibility.Concurrent.Thms`.

- `SSA.Ref.PoolEqT.toRevised` restricts the pinned pool equation to
  parts satisfying the stronger safety test. Conversely,
  `SSA.Ref.TEqAtRev.toPinned` forgets the extra safety condition in
  the **conclusion** of equality at a type. Uniform formula precision
  makes both comparisons and partial and total validity equivalent.
  `SSA.Std.poolEqTRev_iff_pinned` specializes this to the standard heap.
- `SSA.Ref.CEffAlgRev.pred_le_iff` proves that downward closure of
  even one effect predicate holds exactly when the precondition does
  not entail bottom. At bottom, (F9) places inhale below the unit
  effect, which has every predicate. Inhale has none.
  `SSA.Ref.CEffAlg.not_inhale_le_one` proves why the old unguarded
  (F5) precludes (F9).
- `SSA.Std.effRev_le_iff` characterizes the change in the standard
  order. Silmaril corrected the comment on `Ref.CEffAlgRev.LeEnv`
  accordingly. The order can depend on whether the assertion has a state.

### Further Silmaril results about the raw fork laws

Import [`Silmaril.SSA.RevisedForkLaws.Thms`](../../../Silmaril/SSA/RevisedForkLaws/Thms.lean)
for two consequences of the independent
[thread-law proofs](../../../Silmaril/SSA/ThreadLaws/Thms.lean).

- `SSA.Ref.poolLaw_forkForkRev` proves a twelfth field, exchange of
  forks, under equivariance and W1. It applies `PoolEqT.toRevised` to
  `Silmaril.SSA.ThreadLaws.forkFork`.
- `Silmaril.SSA.RevisedForkLaws.not_forkJoin` lifts the nested-fork
  counterexample. On the empty part both trees satisfy revised safety.
  Substitution enters both branches of the raw inner fork. The parallel
  tree can reach bottom. The serial tree stalls without reaching bottom.
  Thus `Silmaril.SSA.RevisedForkLaws.not_poolThreadLaws` rules out the full
  record in the standard heap model with integer names, for **every**
  choice of effects. In particular the full-record premise of
  `Std.CEqRev.sound_std_of_thr` cannot hold in that model.

This distinction matters for the scope of the counterexample. In the
denotation of a typed fork, the child is sequenced with stop. The example
refutes the more general raw-tree field. It does not refute the typed
equation. `forkFirst` and `forkPast` are separate claims.

## Checking the release

The [regressions and audit](../../../tests/ssa/krishnaswami/Revisions.lean)
test the revised rule restrictions, the standard interpretations and
transport of concrete proofs. The audit loads private module data, checks
coverage of all six source trees, and traces types and proof bodies to
their axioms. Kernel replay also checks the imported dependencies.

```sh
lake --wfail build +Silmaril.SSA.KrishnaswamiRevised.Thms +Silmaril.SSA.RevisedForkLaws.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/krishnaswami/Revisions.lean
lake env leanchecker --fresh Silmaril.SSA.KrishnaswamiRevised.Thms
lake env leanchecker --fresh Silmaril.SSA.RevisedForkLaws.Thms
```
