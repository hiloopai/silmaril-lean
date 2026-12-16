module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.UnitPred.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/UnitPred.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}

section FromEff

variable {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
  {hL : ∀ a, I.mach.LocalAct a} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
  {q : LPart 𝔸 W T.Fml}

theorem _root_.SSA.Designated.SC.CEffReg.proof_unit {δ : Fx} (hv : CValidReg L r P)
    (he : CEffReg (EffSem.std hE hI hW1 hL) L r P δ) {π : Pred} (hπ : δ.has π) :
    CUnitReg π r P := fun γ q hq D hD hqD => by
  cases π with
  | ro => exact (he .ro hπ γ q hq D hD hqD).unit_ro (hv γ q hq D hD hqD) hqD
  | det => exact (he .det hπ γ q hq D hD hqD).unit_det (hv γ q hq D hD hqD) hqD
  | nb => exact (he .nb hπ γ q hq D hD hqD).unit_nb (hv γ q hq D hD hqD)

end FromEff

theorem _root_.SSA.Designated.SC.PoolEqAt.proof_unit_iff (hv : CValidReg L r P) (hv' : CValidReg L r' P)
    (h : PoolEqAt r r' P) (π : Pred) : CUnitReg π r P ↔ CUnitReg π r' P := by
  have key : ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.EquivRev I.Mt T.sem D (r.den γ) (r'.den γ) q.1 := fun γ q hq D hD hqD =>
    ⟨⟨safeD_univ (hv γ q hq D hD hqD), safeD_univ (hv' γ q hq D hD hqD),
        (h γ q hq D hD hqD).1⟩,
      ⟨safeD_univ (hv' γ q hq D hD hqD), safeD_univ (hv γ q hq D hD hqD),
        (h γ q hq D hD hqD).2⟩⟩
  exact ⟨fun hu γ q hq D hD hqD =>
      (Pool.EquivSRev.unitP_iff (key γ q hq D hD hqD) π).1 (hu γ q hq D hD hqD),
    fun hu γ q hq D hD hqD =>
      (Pool.EquivSRev.unitP_iff (key γ q hq D hD hqD) π).2 (hu γ q hq D hD hqD)⟩

section Laws

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

section Out

variable [Nonempty T.Fml] {γ : I.env Γ} {h₀ g w : W} {o : Obs}

include hE hI hW1

theorem _root_.SSA.Designated.SC.CUnitReg.proof_out_nb (hv : CValidReg L r P) (hu : CUnitReg .nb r P)
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ O, I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧ O.Nonempty := by
  have hq : supp (𝔸 := 𝔸) ((h₀, emp) : Part 𝔸 W T.Fml) ⊆ supp γ ∪ supp h₀ ∪ supp g := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  exact Pool.NbU.out_nonempty (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
    (safeD_univ (hv γ _ hp _ (Finset.subset_union_left.trans Finset.subset_union_left) hq))
    (hu γ _ hp _ (Finset.subset_union_left.trans Finset.subset_union_left) hq)
    (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right hj

theorem _root_.SSA.Designated.SC.CUnitReg.proof_out_det (hu : CUnitReg .det r P)
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ c₀ : Tree I.sig.R (I.lab l),
      Supports (↑(supp (𝔸 := 𝔸) γ ∪ supp h₀ ∪ supp g) : Set 𝔸) c₀ ∧
      I.Mt.psiDet (I.lab l) (supp γ ∪ supp h₀ ∪ supp g) c₀ h₀ ∧
      I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (Tree.thrF c₀ : T.Tr (I.lab l))))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w := by
  have hq : supp (𝔸 := 𝔸) ((h₀, emp) : Part 𝔸 W T.Fml) ⊆ supp γ ∪ supp h₀ ∪ supp g := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  exact Pool.DetU.out_eq (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
    (hu γ _ hp _ (Finset.subset_union_left.trans Finset.subset_union_left) hq)
    (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right hj

theorem _root_.SSA.Designated.SC.CUnitReg.proof_out_ro (hu : CUnitReg .ro r P)
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ((∃ x : I.lab l, I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (Tree.ret x : T.Tr (I.lab l))))) w) ∨
      I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (⊥ : T.Tr (I.lab l))))) w) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w := by
  have hq : supp (𝔸 := 𝔸) ((h₀, emp) : Part 𝔸 W T.Fml) ⊆ supp γ ∪ supp h₀ ∪ supp g := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  exact Pool.RoU.out_eq (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
    (hu γ _ hp _ (Finset.subset_union_left.trans Finset.subset_union_left) hq)
    (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right hj

theorem _root_.SSA.Designated.SC.CUnitReg.proof_out_ro_one (hu : CUnitReg .ro r P)
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∃ x : I.lab l, I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        some {some (Res.mk ∅ (x, w))}) ∨
      I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some {none} := by
  have hq : supp (𝔸 := 𝔸) ((h₀, emp) : Part 𝔸 W T.Fml) ⊆ supp γ ∪ supp h₀ ∪ supp g := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  exact Pool.RoU.out_one (Model.mt_equivariant hE) (Model.mt_noInvent hI hW1) hW1
    (hu γ _ hp _ (Finset.subset_union_left.trans Finset.subset_union_left) hq)
    (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right hj

end Out

theorem proof_poolLeAt_acquire_release (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm T Γ ξ l .reg)
    (hv : CValidReg L (.acquire v (.release v r)) P) (hv' : CValidReg L r P) :
    PoolLeAt (.acquire v (.release v r)) r P := fun γ q hq D hD hqD => by
  have s1 : I.Mt.SafeDRev T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D
      ((CTm.acquire v (.release v r)).den γ) q.1 := hv γ q hq D hD hqD
  have s2 : I.Mt.SafeDRev T.sem (fun _ => postD L γ q.2) (fun _ => ∅) D (r.den γ) q.1 :=
    hv' γ q hq D hD hqD
  rw [CTm.den_acquire, CTm.den_release] at s1 ⊢
  exact (Pool.LeSRev.acquire_release (safeD_univ s1) (safeD_univ s2)).shows

end Laws

theorem proof_not_effAt_choice_acquire (Es : EffSem I) (π : Pred)
    (v : Tm S .pure ξ.ctx (.base T.lck)) (s r : CTm T Γ ξ l .reg) (γ : I.env Γ) (D : Finset 𝔸)
    (q : LPart 𝔸 W T.Fml) :
    ¬ EffAt Es π L γ D ((CTm.choice (.acquire v s) r).den γ) q := by
  intro h
  have hu := Machine.PiSafeRev.unfold h
  have hsa : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) ((CTm.acquire v s).den γ) :=
    CTm.supports_den (CTm.acquire v s) γ
  rw [CTm.den_acquire] at hsa
  have hx : I.Mt.SegEnd D (Tree.cut ((CTm.choice (.acquire v s) r).den γ)) q.1.1
      (D ∪ supp q.1.1 ∪ supp (I.flipS.l, q.1.1))
      (Sum.inr (Tree.fs 𝔸 (Tree.node (⟨.inr .acquire, T.lckN.nm (I.val v.lg γ)⟩ :
        (thrSigF 𝔸 T.Fml I.sig).Act) fun _ => s.den γ))) q.1.1 := by
    rw [CTm.cut_den_choice]
    refine Machine.SegEnd.step (join_emp _)
      ⟨_, I.flipS.step_eq _, Or.inl rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
      (Finset.disjoint_empty_left _) (join_emp _) ?_
    rw [I.flipS.pick_l, CTm.den_acquire]
    have e := Tree.cut_thr (𝔸 := 𝔸) (Fml := T.Fml) (S := I.sig) (X := I.lab l) ThrKind.acquire
      (T.lckN.nm (I.val v.lg γ)) (fun _ => s.den γ)
    exact Eq.mpr (congrArg (fun t => I.Mt.SegEnd _ t q.1.1 _ _ q.1.1) e)
      (Machine.SegEnd.ret _ _ _)
  exact (hu.node _ _ _ hx).1 _ _ (Tree.fs_val hsa)

end Ref

end SSA.Designated
