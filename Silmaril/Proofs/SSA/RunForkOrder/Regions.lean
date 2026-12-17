module

public import Silmaril.SSA.KrishnaswamiRunTriples.Thread.PoolLawGoals.Thms
public import Silmaril.SSA.RunCong.Interface.Thms
import Silmaril.SSA.RunCong.ThreadLaws.Trees.Thms

/-!
# Local fork laws from the total safety of the moved region

Independent proofs using Neel Krishnaswami's `SC/Thread/PoolLawGoals.lean`
and Silmaril's SC tree laws on valid runs. See
`docs/ssa/ssa-v2/comparisons/run-fork-order.md`.
-/

public section

namespace SSA.RunForkOrder.Proofs

open SSA.Designated SSA.Designated.Ref SSA.Designated.SC Nom SepAlg
open scoped ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {U : S.Ty} {F Φ : CAssn T Γ}

private theorem anyReturn {X : Type} [Nominal A X] {c : T.Tr X}
    {post : Finset A → Set (X × Part A W T.Fml)} {D : Finset A} {p : Part A W T.Fml}
    (v : Pool.ValidRuns I.Mt T.sem post (fun _ => ∅) D c p) :
    Pool.ValidRuns I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D c p :=
  v.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl)

-- Any admitted obligation token supplies *some* level and lockset.
private theorem totalAt {c : CTm T Γ ξ l .reg} (hc : CValidRegT L c F)
    {γ : I.env Γ} {q : LPart A W T.Fml} (hq : q ∈ F.sat γ)
    {D : Finset A} (he : supp γ ⊆ D) (hp : supp q.1 ⊆ D) :
    ∃ lvl post stops m O, I.Mt.SafeDTotRev True T.sem lvl post stops D (c.den γ) q.1 m O := by
  obtain ⟨m, O, ha⟩ := SSA.Ref.exists_allows q.2
  exact ⟨_, _, _, m, O, hc γ q hq D he hp m O ha⟩

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.mach.step a w ≠ some ∅)

include he hi hw hl h0

/-- A local child can run first. Its total contract may have any exit
post. Both complete programs must be partially valid at the common type. -/
theorem forkFirst (P Q : FmlIn T Γ) {c : CTm T Γ ξ (.arr .unit) .reg}
    {Lc : LTyR T.parts Γ (.arr .unit)} (d : CTm T Γ ξ (.arr U) .reg)
    (r : CTm T (U :: Γ) ξ.c l .reg) (hc : c.Local) (hp : Φ.IsPure) (hf : F.Entails Φ)
    (ht : CValidRegT Lc c (((Designated.Ref.obsA T Γ Q.lv ∅).star P.assn).and Φ))
    (v : (scRuns T).ValidReg L
      (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk)) F)
    (v' : (scRuns T).ValidReg L (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) F) :
    PoolRelRuns.Reg L (.fork P Q c (.slet (.lam (.join (.var (.s .z)) (r.ren MRen.wkC.liftC))) d.wk))
      (.slet (.lam (CTm.wk (.slet (.lam r) d))) c) F := by
  intro γ q hq D hg hn
  have a := v γ q hq D hg hn
  have b := v' γ q hq D hg hn
  refine ⟨Pool.ValidRuns.names hw a, Pool.ValidRuns.names hw b, ?_⟩
  rw [den_forkFirst] at a ⊢
  rw [den_firstFork] at b ⊢
  refine Pool.EquivR.fork_first_runs hw (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
    (Model.mt_persAct hl hw) T.sem_smul (Model.mt_not_blocked h0) (CTm.den_childStops d γ)
    (CTm.den_local_reg hl hw c hc γ) ?_ (anyReturn a) (anyReturn b)
  intro pc pp hm hj
  rw [part_W1 hw pc pp q.1 hj] at hn
  refine totalAt ht (q := (pc, Obs.obs Q.lv ∅)) ?_ hg (Finset.subset_union_left.trans hn)
  exact ⟨⟨(emp, Obs.obs Q.lv ∅), (pc, Obs.none), ⟨rfl, rfl⟩, ⟨hm, rfl⟩,
    join_comm (join_emp pc), Obs.join_none_right _⟩, hp γ q _ (hf γ hq)⟩

/-- A fork commutes with a local, total parent prefix. At a fitting
start the fork precondition is precise, so every split gives the
parent the part satisfying the frame assertion. -/
theorem forkPast (P Q : FmlIn T Γ) (c : CTm T Γ ξ (.arr .unit) .reg)
    {d : CTm T Γ ξ (.arr U) .reg} {Ld : LTyR T.parts Γ (.arr U)}
    (r : CTm T (U :: .base T.tid :: Γ) ξ.c.c l .reg) (hd : d.Local) (ht : CValidRegT Ld d F)
    (v : (scRuns T).ValidReg L (.fork P Q c (.slet (.lam r) d.wk)) (P.assn.star F))
    (v' : (scRuns T).ValidReg L (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d)
      (P.assn.star F)) :
    PoolRelRuns.Reg L (.fork P Q c (.slet (.lam r) d.wk))
      (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren MRen.swap9BA))) d) (P.assn.star F) := by
  intro γ q hq D hg hn
  have a := v γ q hq D hg hn
  have b := v' γ q hq D hg hn
  refine ⟨Pool.ValidRuns.names hw a, Pool.ValidRuns.names hw b, ?_⟩
  rw [den_forkPast] at a ⊢
  rw [den_pastFork] at b ⊢
  have u := anyReturn a
  have z := anyReturn b
  by_cases hpr : Precise T.sem (P.at γ)
  · refine Pool.EquivR.fork_past_runs hw (Model.mt_equivariant he) (Model.mt_noInvent hi hw)
      (Model.mt_persAct hl hw) T.sem_smul (Model.mt_not_blocked h0)
      (CTm.den_local_reg hl hw d hd γ) ?_ u z
    intro pc pp hm hj
    obtain ⟨x, y, hx, hy, hxy⟩ := hq
    obtain rfl : pc = x.1 := hpr _ _ _ hm hx.1 (Sub.of_join_left hj) (Sub.of_join_left hxy.1)
    obtain rfl : pp = y.1 := join_cancel (join_comm hj) (join_comm hxy.1)
    rw [part_W1 hw x.1 y.1 q.1 hxy.1] at hn
    exact totalAt ht hy hg (Finset.subset_union_right.trans hn)
  · -- Either direction would test the fork at a sound start.
    refine ⟨Pool.LeR.of_valid_pools hw u z ?_, Pool.LeR.of_valid_pools hw z u ?_⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ valid _
      exact (hpr (Pool.not_thrFault_fork (valid.sound.thread (FMap.val_single_self _ _)).1).1).elim
    · intro _ _ _ _ _ _ _ _ _ _ _ _ valid
      exact (hpr (Pool.not_thrFault_fork (valid.sound.thread (FMap.val_single_self _ _)).1).1).elim

end SSA.RunForkOrder.Proofs
