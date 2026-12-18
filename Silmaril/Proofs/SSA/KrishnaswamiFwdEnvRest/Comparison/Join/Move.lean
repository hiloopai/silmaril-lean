module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Join.Defs
import Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Fork.Thms
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Comparison

/-! An independent variant of Neel Krishnaswami’s private-token objection at
aadc952f. The node is a join on a stopped thread. See
`docs/ssa/ssa-v2/krishnaswami-fwd-env-rest.md` and `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Vf0941925.SC.Pool.AfterNode

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg
open OldMake (S M sem Jr Rs own d P C D)

noncomputable section

attribute [local instance] OldMake.unitWorld OldMake.unitSep OldMake.partSep OldMake.tokSep envAction

namespace Proofs

open OldMake.Proofs (oneFit empSupp)

theorem afterMarked : F emp := rfl

theorem beforeUnmarked : ¬ F handle := by
  intro he
  have h := congrArg (fun p : P => p.2.1.val 1) he
  change some _ = none at h
  cases h

theorem invariant (π : FinPerm ℕ) (p : E.Q) (hp : F p) : F (π • p) := by
  change p = (emp : P) at hp
  subst p
  exact NomSepAlg.smul_emp π

theorem handleFixed (π : FinPerm ℕ) (hπ : π 1 = 1) : π • handle = handle := by
  unfold handle
  rw [smul_hdl, hπ]

private theorem labelFixed (π : FinPerm ℕ) (hπ : π 1 = 1) : π • label = label := by
  unfold label lab
  rw [MvLbl.smul_node, Lbl.smul_join, hπ, NomSepAlg.smul_emp]

theorem named : E.Named D where
  part _ _ _ := rfl
  move π hπ _ _ _ _ _ _ hm := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
    have h := hπ 1 (by simp [D])
    exact ⟨handleFixed π h, Finset.map_empty _, Finset.map_empty _, labelFixed π h, rfl, NomSepAlg.smul_emp π⟩
  known _ _ _ _ _ _ hm := hm.2.1 ▸ Finset.empty_subset _
  made s _ _ _ _ _ _ hs _ hm := by
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
    exact ⟨empSupp, fun π hπ => labelFixed π (hπ 1 (Finset.mem_union_left _
      (Finset.mem_union_left _ (hs (by simp [D])))))⟩
  fresh _ _ _ _ _ _ hm := by
    obtain ⟨_, _, _, rfl, _⟩ := hm
    exact Finset.empty_subset _

theorem back : BackHyp M sem E id own D :=
  { OldMake.hyp.back with named := named }

theorem hyp : FwdHyp M sem E id own D Rs F id d Jr :=
  { OldMake.hyp with
    back := back
    fEq := fun π _ p h => invariant π p h
    tight := fun _ _ _ _ _ _ h => h.2.2.1.trans h.2.1.symm
    tEq := fun _ _ _ => rfl
    dEq := fun π _ _ => (Tree.smul_bot π).symm
    jEq := fun _ _ _ _ _ => trivial
    res := fun _ _ π _ _ => Tree.smul_bot π }

theorem bare (p : P) : obs.part (lib p) = p := stripTok_empty p

private theorem strip : stripTok {1} handle = emp := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals
    apply FMap.ext_val
    funext a
    by_cases ha : a = 1 <;> simp [stripTok, handle, hdl, FMap.without, ha] <;> rfl

theorem shown : (SSA.Ve2a996fe.SC.Pool.LzSt.shown x) = emp := by
  unfold SSA.Ve2a996fe.SC.Pool.LzSt.shown
  rw [show x.pool.lk.dom = ∅ from rfl, Finset.empty_sdiff, Finset.filter_empty, markHeld_empty]
  exact strip

private theorem joinAct : EAct sem tbl handle lab (tbl.thDel 1) emp :=
  .node trivial (TAct.join 1 () emp (join_comm (join_emp _)) (FMap.val_single_self _ _) (join_emp _))

private theorem del : tbl.thDel 1 = Tbl.nil := by
  unfold Tbl.thDel
  have e : tbl.th.erase 1 = FMap.empty := by
    apply FMap.ext_val
    funext a
    by_cases ha : a = 1 <;> simp [ha]
  rw [e]
  rfl

theorem prod (σ : C) (p : P)
    (hpool : σ.pool = FMap.empty ∨ σ.pool = rest.pool)
    (ht : σ.toTbl = Tbl.nil ∨ σ.toTbl = tbl)
    (hk : σ.tok = FMap.empty) (ho : σ.out = FMap.empty) (hr : σ.rest = emp) :
    BigJoin (σ.part p) σ.slots p := by
  refine BigJoin.of_take Cfg.env_mem_slots (SSA.V35c1ddb8.BigJoin.of_all_emp ?_) (join_emp _)
  intro i hi
  cases i with
  | env => exact ((Finset.mem_erase.1 hi).1 rfl).elim
  | rest => exact hr
  | tok a => exact Cfg.part_tok_none (by rw [hk]; rfl)
  | out a => simp only [Cfg.part, ho]; rfl
  | lock a =>
    have h : σ.lk = FMap.empty := ht.elim (congrArg Tbl.lk) (congrArg Tbl.lk)
    simp only [Cfg.part, h]; rfl
  | ent a =>
    rcases ht with ht | ht
    · have h : σ.th = FMap.empty := congrArg Tbl.th ht
      simp only [Cfg.part, h]; rfl
    · have h : σ.th = FMap.single 1 ((), .stopped emp) := congrArg Tbl.th ht
      simp only [Cfg.part, h]
      by_cases he : a = 1 <;> simp [he, ThrE.part]
  | thr a =>
    rcases hpool with h | h
    · simp only [Cfg.part, h]; rfl
    · simp only [Cfg.part, h]
      by_cases he : a = 0 <;> simp [rest, OldMake.one, Cfg.one, he]

theorem restProd (p : P) : BigJoin (rest.part p) rest.slots p :=
  prod _ _ (.inr rfl) (.inl rfl) rfl rfl rfl

theorem emptyFit : FitsAt sem zero emp emp :=
  ⟨bigJoin_cfg0 _, (oneFit 0 ⊥).agree, (oneFit 0 ⊥).good,
    Finset.disjoint_empty_left _⟩

theorem oldFit : FitsAt sem real handle handle where
  prod := prod _ _ (.inl rfl) (.inr rfl) rfl rfl rfl
  agree := by
    change tbl.Agree handle
    constructor
    · intro a
      by_cases he : a = 1 <;> simp [handle, hdl, he]
    · exact fun _ => rfl
    · intro a Q h
      by_cases he : a = 1 <;> simp [he] at h
    · exact fun _ _ _ _ => rfl
  good := by
    change tbl.Good sem
    constructor
    · intros; contradiction
    · intro a Q p h
      by_cases he : a = 1 <;> simp [he] at h
      exact h.symm
    · intros; contradiction
  out := Finset.disjoint_empty_left _

theorem inner : BsEnv sem E (zero, handle, handle) ∅ ∅ label true (zero, emp, emp) :=
  BsEnv.env ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun _ h => by cases h; exact Finset.disjoint_empty_left _)
    ⟨_, _, joinAct⟩ (bigJoin_cfg0 _)

theorem outer : BsEnv sem obs (q handle) ∅ ∅ label true (q emp) := by
  refine BsEnv.env (.inr ⟨inner, rfl, rfl⟩) (fun _ h => by cases h; exact Finset.disjoint_empty_left _) ?_ ?_
  · rw [bare, bare]
    exact ⟨_, _, joinAct⟩
  · rw [bare]
    exact restProd _

theorem realMove : Move sem real handle label zero emp := by
  have h := Move.node (σ := real) joinAct (Finset.disjoint_empty_left _)
  rw [del] at h
  exact h

end Proofs

end
end SSA.Vf0941925.SC.Pool.AfterNode
