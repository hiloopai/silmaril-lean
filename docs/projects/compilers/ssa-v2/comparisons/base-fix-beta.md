# Base S7 · Fix unfolding and folding with an active invariant

Neel Krishnaswami’s *ssa-v2*, [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md),
`80df7eaef18731316a51ccf036a32b6eb662b033`.
Compare `notes/lab-assertions.md` §§4.6 and 6.1,
`notes/lab-assertions-theory.md` §§1.6–1.8, 8.3 and
`lean/SSA/Ref/{Beta,Sound}.lean`. These are new counterexamples.

**Neither direction of unrestricted fix β preserves typing.** Two
[loops][defs] take the first exit in one round. Both tests keep
Krishnaswami’s five standard heap contracts and empty axiom table.

| Question | [Public API in `SSA.BasePreservation.FixBeta`][api] |
| --- | --- |
| Does a partial or total loop typing imply a typing of the unfolding? | **No.** [`Read.folded`][folded] is total with all three effect promises. [`Read.no_unfold`][domain] rules out every mode and grade, even with a permissive exit. |
| Does typing the unfolding suffice to type the loop? | **No.** [`Release.unfolded`, `projected`][release] give totality, determinism and nonblocking at an empty-heap exit. [`Release.no_fold`][fold] excludes every choice of invariant, variant and order. Supply one environment to witness an inhabited context. |
| Could another proof repair either example? | Each `needs_invariance` excludes **all** proofs of the good spelling omitting `roInv`. Each `no_equation` excludes **every** comparison with the bad spelling at that contract by [syntactic presupposition](base-endpoints.md). |
| Does the failure persist in a parallel thread? | [`Read.thread`, `Release.thread`][beside] prove it in either position, beside an immediate return. Both spellings satisfy `RTm.Thr`. |

The positive, equational and parallel results use `HeapTypicality.effects`.
The two root typing impossibilities allow **any** base effect algebra.
For partial versions of the positive examples apply `Der.forgetLab`.

## What goes wrong

In the first test the caller owns one zero cell at a known address.
The body observes unit on **some** zero cell and calls the exit,
which reads the known address. While checking the loop, `roInv`
preserves the exact cell across the observation. After unfolding,
the read lies inside the observation premise. The only possible
frame of its footprint is empty. The read must therefore succeed
at the known address even if the only cell is elsewhere.
The [domain test][domain] extends the base read argument through
label pairs and projections, following the **actual** unfolded syntax.

The loop uses the empty order on unit, which is well founded and
transitive. Thus transitivity alone cannot repair preservation with
unrestricted read-only invariance. For the same forward step,
[`fix_beta_total`](../../ssa-base-structure.md) already removes the
need for transitivity in the regular fragment.

In the release test a newly acquired cell is passed to the exit that observes
and consumes it. Only in the unfolding can the invariant cover
the entire acquisition and disposal. The [binding test][fold]
uses `bind_tree` and the [stoup obstruction](base-invariant.md).
Even a total variant with hidden names cannot help. Choose a run
whose bound names avoid the variant as well as the environment.

These failures use ghost instructions. They leave the
[restricted forward](base-contextual-beta.md) and
[embedded forward](base-total-exits.md) proofs intact. The two
spellings always have the same tree by Krishnaswami’s
`RTm.den_fix_beta`. The thread tests concern typing and give no
[parallel equation congruence](base-par-beta.md).

## Public client

```lean
import Silmaril.SSA.BasePreservation.FixBeta.Thms

open SSA SSA.Ref SSA.BasePreservation SSA.BasePreservation.Escape
open FixBeta

example :
    let s := Read.exit ℕ
    let t := Read.body ℕ
    Proven (.lab .part (Read.out ℕ) (.fix s t) (Read.input ℕ .one)) ∧
      ¬ Proven (.lab .part (Read.out ℕ) (unfoldOnce s t) (Read.input ℕ .none)) :=
  ⟨.forgetLab Read.folded, Read.no_unfold .part .none⟩

example :
    let s := Invariant.dispose ℕ (Γ := [])
    let t := Release.body ℕ
    let M := LTyR.arr Invariant.loc (Invariant.cell ℕ) Fx.detNb
    Proven (.lab .tot (Invariant.emptyExit ℕ) (unfoldOnce s t) M) ∧
      ¬ Proven (.eqLab (Invariant.emptyExit ℕ) (.fix s t) (unfoldOnce s t) M) :=
  ⟨Release.unfolded, Release.no_equation (Γ := []) () .detNb _⟩

#check Read.thread ℕ true
#check Release.thread (N := ℕ) (Γ := []) () false
```

```sh
mod=Silmaril.SSA.BasePreservation.FixBeta.Thms
lake build --wfail +$mod
lake env leanchecker --fresh $mod
```

[api]: ../../../../../Silmaril/SSA/BasePreservation/FixBeta/Thms.lean
[defs]: ../../../../../Silmaril/SSA/BasePreservation/FixBeta/Defs.lean
[folded]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/FixBeta/Read.lean
[domain]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/FixBeta/Domain.lean
[release]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/FixBeta/Release.lean
[fold]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/FixBeta/Fold.lean
[beside]: ../../../../../Silmaril/Proofs/SSA/BasePreservation/FixBeta/Beside.lean
