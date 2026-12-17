# SC choice and the first-segment bridge on runs

[**Neel Krishnaswami**][notice], *ssa-v2*, `notes/concurrent/refinement.md`
§4.15, stage 2, row 8, at `212a869c4e9041f8e76f2ae708ad5dfabe25f039`.
**On the standard heap, `r ⊕ s = s` at a given label post holds
exactly when both branches are valid on runs at that post and every
observation of `r` is possible for `s`.** This includes reachable
joint deadlock as well as completion, finite observation, divergence,
and infinitely many marked moves. The general theorem gives the
machine assumptions for this characterization.

Krishnaswami defined the SC machine, the scheduler, the order, and the
cut bridge. The Silmaril proofs dated 17 December 2026 use his
[run-based sequencing theorem][bind] and [run equality][interface].
In particular, the five scheduler agreements adapt his
`lean/SSA/SC/Conc/Flip.lean`. The exact releases are unchanged.

## Proof index

The common library names the five-clause region relations `PoolLeAtR`
and `PoolEqAtR`. The source at the reference revision uses `PoolLeAt`
and `PoolEqAt`. Below, `Pool` means `SSA.Pool`, region lemmas live in
`SSA.Designated.Ref`, and methods of region relations in `SSA.Designated.SC`.

| Claim or source API | Public statement and premises |
| --- | --- |
| `SC/Thread/PoolLeRCut` | Krishnaswami’s [`Pool.LeR.of_cut`, `Pool.EquivR.of_cut`][cut] already take `ValidRuns`. They ask for W1, machine and formula equivariance, no invention and I0. |
| Initial bridge, (P9a) | [`Pool.EquivRet.of_agreeNom_runs`][bridge] compares lifted base trees. `Pool.EquivR.bind_thrF_of_agreeNom_runs` permits a common supported continuation and any indexed stop post. |
| `SC/Conc/LePoolR`, region bridge | [`AgreeAtRuns.poolEqAt`][bridge] gives the two observational inclusions. [`AgreeAtRuns.ceqReg`][typed] keeps the requested label post. Both use the cut hypotheses without requiring machine locality. |
| `SC/Conc/Flip` | [`agreeAt_flipDiscard_runs`, `agreeAt_choice_self_runs`, `agreeAt_flipSwap_runs`, `agreeAt_flipAssoc_runs`, `agreeAt_flipCommute_runs`][flip] give agreement without validity premises. The last rule moves the flip past an independent operation and swaps the bound variables. |
| `SC/Thread/SafeDChoice`, `SC/Conc/LePool` | [`SSA.Machine.Sched.validRuns_choice_iff`][sched] for arbitrary indexed return and stop posts. [`cValidReg_choice_runs_iff`][order] for the original region triple. Neither requires monotonicity or any additional machine law. |
| Choice inclusions | [`poolLeAt_choice_left_runs`, `poolLeAt_choice_right_runs`][order] ask for run validity only of the branch being included. |
| Binary congruence | [`Pool.LeR.choice_runs`, `Pool.EquivR.choice_runs`][sched] require persistence, W1, equivariance and no invention. [`PoolRelRuns.Reg.choice`][typed] derives persistence from locality. These do not require I0. |
| Least upper bound and absorption | [`poolLeAt_choice_runs_iff`, `PoolLeAtR.choice_runs`, `poolEqAt_choice_runs_iff`][order] combine the cut assumptions with locality on valid regions. |
| Typed refinement and equality | [`ceqReg_pool_runs_le_iff`, `ceqReg_pool_runs_le_iff'`, `ceqReg_pool_runs_iff_le`][typed] retain the original post. The primed form uses `RunEffects.RegLe`, pointwise `Pool.LeRet`. The [standard heap][std] discharges the model assumptions. |

W1 says that the support of a join is the union of the two supports.
I0 is `∀ a w, step a w ≠ some ∅`. It permits faults in the machine
and waiting at thread operations. The validity premise excludes faults
on the runs being compared.

## What the bridge needs

For [standard heap equations and observe-discard](standard-laws-on-runs.md),
it suffices to test first-segment agreement on parts admitting a fitting start.

For deterministic base lifts, [one common nominal exit](common-exit.md)
suffices to construct the agreement used by the bridge under the
machine laws stated there.

The earlier [`AgreeAt`][old] supplies agreement conditionally on
structural safety of the lifted base prefixes. [`AgreeAtRuns`][defs]
asks for agreement when those prefixes are valid on runs. The endpoint
premises in this bridge are run triples for the **whole** regions.
This does not establish that an arbitrary historical `AgreeAt` witness
suffices, or that validity implies structural safety.

1. [`Pool.ValidRuns.thrF_of_bind`][prefix] extracts run validity of
   each supported base prefix. [The replay][track] changes the result
   type of the observer by suppressing moves that take results. Up to
   return, its moves and the principal’s steps can be replayed with
   the continuation attached. After return there are no live threads
   and only the principal’s outbox can be populated. This argument
   uses that the prefix has no thread nodes.
2. `Tree.cut_bind` and `Machine.AgreeNom.bind` put the common
   continuation inside each first segment. `EquivR.of_cut` then
   compares the endpoints directly. The [five scheduler agreements][flip]
   supply their witnesses without testing prefix safety.
3. [The choice proof][pick] allows observer moves before the flip.
   Conversely, each outcome can take one step to the exact branch start
   without changing its known names or part. Run-based bind compares
   corresponding branches. Discarding a duplicate choice gives the
   least upper bound.
4. `ceqReg_pool_runs_iff` combines both endpoint triples with any
   five-clause equation, including the [thread laws][laws], to give
   `PoolRelRuns.Reg` at `Machine.namesPost (postD L γ q.2)`. This uses
   W1 and does not require a loop congruence or a termination premise.

## Public client

Save as `Client.lean` and run the commands below from the repository root.

```lean
import Silmaril.SSA.RunCong.Choice.Std.Thms

open SSA SSA.Designated SSA.Designated.Ref SSA.Designated.SC Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {r s : CTm T Γ ξ l .reg} {P : CAssn T Γ}

-- The scheduler swap equation with its original label post.
example (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
    (h0 : ∀ a w, I.mach.step a w ≠ some ∅)
    (hr : (scRuns T).ValidReg L r P) (hs : (scRuns T).ValidReg L s P) :
    PoolRelRuns.Reg L (CTm.choice r s) (CTm.choice s r) P :=
  (agreeAt_flipSwap_runs r s P).ceqReg he hi hw h0
    (cValidReg_choice_runs_iff.2 ⟨hr, hs⟩) (cValidReg_choice_runs_iff.2 ⟨hs, hr⟩)

-- Extract the full pointwise LeRet order from absorption on the standard heap.
namespace SSA.Designated.SC.Std

example {Γ₀ : Ctx SSA.Std.sigD16} {ζ : Comp Γ₀} {k : SSA.Std.sigD16.LTy}
    {K : LTyR (thr ℕ).parts Γ₀ k} {u v : CTm (thr ℕ) Γ₀ ζ k .reg}
    {F : CAssn (thr ℕ) Γ₀} (h : PoolRelRuns.Reg K (CTm.choice u v) v F) :
    RunEffects.RegLe u v F :=
  (ceqReg_poolEq_runs_le_iff'.1 h).2.2

end SSA.Designated.SC.Std

#print axioms SSA.Pool.ValidRuns.thrF_of_bind
#print axioms SSA.Designated.SC.AgreeAtRuns.poolEqAt
#print axioms SSA.Designated.Ref.ceqReg_pool_runs_le_iff
```

```sh
m=Silmaril.SSA.RunCong.Choice.Std.Thms
lake build --wfail "+$m"
lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean
make check CHECK_TARGETS="+$m"
lake env leanchecker --fresh "$m"
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[bind]: run-cong-bind.md
[interface]: run-cong-interface.md
[laws]: run-cong-thread-laws.md
[old]: ../../../../Silmaril/SSA/KrishnaswamiDesignations/Conc/LawAgree/Defs.lean
[cut]: ../../../../Silmaril/SSA/KrishnaswamiErasure/Thread/PoolLeRCut/Thms.lean
[defs]: ../../../../Silmaril/SSA/RunCong/Choice/Defs.lean
[typed]: ../../../../Silmaril/SSA/RunCong/Choice/Thms.lean
[order]: ../../../../Silmaril/SSA/RunCong/Choice/Order/Thms.lean
[bridge]: ../../../../Silmaril/SSA/RunCong/Choice/Bridge/Thms.lean
[prefix]: ../../../../Silmaril/SSA/RunCong/Choice/Prefix/Thms.lean
[sched]: ../../../../Silmaril/SSA/RunCong/Choice/Scheduler/Thms.lean
[flip]: ../../../../Silmaril/SSA/RunCong/Choice/Flip/Thms.lean
[std]: ../../../../Silmaril/SSA/RunCong/Choice/Std/Thms.lean
[track]: ../../../../Silmaril/Proofs/SSA/RunCong/Choice/Prefix.lean
[pick]: ../../../../Silmaril/Proofs/SSA/RunCong/Choice/Scheduler.lean
