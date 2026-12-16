# Neel Krishnaswami’s revised SSA calculus

**Neel Krishnaswami** wrote the revised definitions and proofs in *ssa-v2*
through `dc2923236a7349a66e9b3a9670d6590f23c112b5`. The Git tree for
`lean/` is `74a0f7494e28988cb695f7de7da3f266e2967536`. Silmaril publishes
this adaptation with his permission. See the [original guide](ssa-krishnaswami.md)
for third-party references and the [notice](../../NOTICES/KrishnaswamiSSA/README.md)
for the original source revision, `80df7eaef18731316a51ccf036a32b6eb662b033`.

Use the [extensions](ssa-krishnaswami-extensions.md) to apply later
results directly to the pinned judgments. The revised topics below use the
later definitions. Both sets of theorems can be imported in the same file.

## Names and imports

For a revised topic from `lean/SSA/X/Y.lean` import
`Silmaril.SSA.KrishnaswamiRevised.X.Y.Thms`. Declarations remain in
`SSA`. Changed names use `Rev` at the first component that must be
distinguished. For example, `SSA.Machine.TEqRev.trans` concerns the revised
predicate. `SSA.Machine.Bisim.tEqRev` starts from the shared definition of
bisimulation. The original `TEq.trans` and `Bisim.tEq` keep their original
types. Source comments may use Krishnaswami’s original spellings.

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

## Building the comparisons

```sh
lake --wfail build +Silmaril.SSA.KrishnaswamiRevised.Compatibility.Safety.Thms +Silmaril.SSA.KrishnaswamiRevised.Compatibility.Subtyping.Thms
```
