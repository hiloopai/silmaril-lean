module

public import Silmaril.SSA.Krishnaswami9BA.Conc.UnitPred.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/UnitPred.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyRD16 T.parts Γ l} {r r' : CTm9BA T Γ ξ l .reg} {P : CAssnD16 T Γ}

section FromEff

variable {hE : I.mach.Equivariant} {hI : I.mach.NoInvent} {hW1 : NomSepAlg.W1 𝔸 W}
  {hL : ∀ a, I.mach.LocalAct a} {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
  {q : LPart 𝔸 W T.Fml}

theorem CEffReg9BA.proof_unit {δ : Fx} (hv : CValidReg9BA L r P)
    (he : CEffReg9BA (EffSemD16.std hE hI hW1 hL) L r P δ) {π : Pred} (hπ : δ.has π) :
    CUnitReg π r P := fun γ q hq D hD hqD => by
  cases π with
  | ro => exact (he .ro hπ γ q hq D hD hqD).unit_ro (hv γ q hq D hD hqD) hqD
  | det => exact (he .det hπ γ q hq D hD hqD).unit_det (hv γ q hq D hD hqD) hqD
  | nb => exact (he .nb hπ γ q hq D hD hqD).unit_nb (hv γ q hq D hD hqD)

end FromEff

theorem PoolEqAt9BA.proof_unit_iff (hv : CValidReg9BA L r P) (hv' : CValidReg9BA L r' P)
    (h : PoolEqAt9BA r r' P) (π : Pred) : CUnitReg π r P ↔ CUnitReg π r' P := by
  have key : ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.EquivRev I.Mt T.sem D (r.den γ) (r'.den γ) q.1 := fun γ q hq D hD hqD =>
    ⟨⟨safeD_univD16 (hv γ q hq D hD hqD), safeD_univD16 (hv' γ q hq D hD hqD),
        (h γ q hq D hD hqD).1⟩,
      ⟨safeD_univD16 (hv' γ q hq D hD hqD), safeD_univD16 (hv γ q hq D hD hqD),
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

theorem CUnitReg.proof_out_nb (hv : CValidReg9BA L r P) (hu : CUnitReg .nb r P)
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ O, I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧ O.Nonempty := by
  have hq : supp (𝔸 := 𝔸) ((h₀, emp) : Part 𝔸 W T.Fml) ⊆ supp γ ∪ supp h₀ ∪ supp g := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  exact Pool.NbU.out_nonempty (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) hW1
    (safeD_univD16 (hv γ _ hp _ (Finset.subset_union_left.trans Finset.subset_union_left) hq))
    (hu γ _ hp _ (Finset.subset_union_left.trans Finset.subset_union_left) hq)
    (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right hj

theorem CUnitReg.proof_out_det (hu : CUnitReg .det r P)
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
  exact Pool.DetU.out_eq (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) hW1
    (hu γ _ hp _ (Finset.subset_union_left.trans Finset.subset_union_left) hq)
    (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right hj

theorem CUnitReg.proof_out_ro (hu : CUnitReg .ro r P)
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ((∃ x : I.lab l, I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (Tree.ret x : T.Tr (I.lab l))))) w) ∨
      I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (⊥ : T.Tr (I.lab l))))) w) ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w := by
  have hq : supp (𝔸 := 𝔸) ((h₀, emp) : Part 𝔸 W T.Fml) ⊆ supp γ ∪ supp h₀ ∪ supp g := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  exact Pool.RoU.out_eq (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) hW1
    (hu γ _ hp _ (Finset.subset_union_left.trans Finset.subset_union_left) hq)
    (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right hj

theorem CUnitReg.proof_out_ro_one (hu : CUnitReg .ro r P)
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∃ x : I.lab l, I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        some {some (Res.mk ∅ (x, w))}) ∨
      I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some {none} := by
  have hq : supp (𝔸 := 𝔸) ((h₀, emp) : Part 𝔸 W T.Fml) ⊆ supp γ ∪ supp h₀ ∪ supp g := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  exact Pool.RoU.out_one (ModelD16.mt_equivariant hE) (ModelD16.mt_noInvent hI hW1) hW1
    (hu γ _ hp _ (Finset.subset_union_left.trans Finset.subset_union_left) hq)
    (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right hj

end Out

theorem proof_poolLeAt_acquire_release (v : Tm S .pure ξ.ctx (.base T.lck)) (r : CTm9BA T Γ ξ l .reg)
    (hv : CValidReg9BA L (.acquire v (.release v r)) P) (hv' : CValidReg9BA L r P) :
    PoolLeAt (.acquire v (.release v r)) r P := fun γ q hq D hD hqD => by
  have s1 : I.Mt.SafeDRev T.sem (fun _ => postDD16 L γ q.2) (fun _ => ∅) D
      ((CTm9BA.acquire v (.release v r)).den γ) q.1 := hv γ q hq D hD hqD
  have s2 : I.Mt.SafeDRev T.sem (fun _ => postDD16 L γ q.2) (fun _ => ∅) D (r.den γ) q.1 :=
    hv' γ q hq D hD hqD
  rw [CTm9BA.den_acquire, CTm9BA.den_release] at s1 ⊢
  exact (Pool.LeSRev.acquire_release (safeD_univD16 s1) (safeD_univD16 s2)).shows

end Laws

theorem proof_not_effAt_choice_acquire (Es : EffSemD16 I) (π : Pred)
    (v : Tm S .pure ξ.ctx (.base T.lck)) (s r : CTm9BA T Γ ξ l .reg) (γ : I.env Γ) (D : Finset 𝔸)
    (q : LPart 𝔸 W T.Fml) :
    ¬ EffAtD16 Es π L γ D ((CTm9BA.choice (.acquire v s) r).den γ) q := by
  intro h
  have hu := Machine.PiSafeRev.unfold h
  have hsa : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) ((CTm9BA.acquire v s).den γ) :=
    CTm9BA.supports_den (CTm9BA.acquire v s) γ
  rw [CTm9BA.den_acquire] at hsa
  have hx : I.Mt.SegEnd D (Tree.cut ((CTm9BA.choice (.acquire v s) r).den γ)) q.1.1
      (D ∪ supp q.1.1 ∪ supp (I.flipS.l, q.1.1))
      (Sum.inr (Tree.fs 𝔸 (Tree.node (⟨.inr .acquire, T.lckN.nm (I.val v.lg γ)⟩ :
        (thrSigF 𝔸 T.Fml I.sig).Act) fun _ => s.den γ))) q.1.1 := by
    rw [CTm9BA.cut_den_choice]
    refine Machine.SegEnd.step (join_emp _)
      ⟨_, I.flipS.step_eq _, Or.inl rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
      (Finset.disjoint_empty_left _) (join_emp _) ?_
    rw [I.flipS.pick_l, CTm9BA.den_acquire]
    have e := Tree.cut_thr (𝔸 := 𝔸) (Fml := T.Fml) (S := I.sig) (X := I.lab l) ThrKind.acquire
      (T.lckN.nm (I.val v.lg γ)) (fun _ => s.den γ)
    exact Eq.mpr (congrArg (fun t => I.Mt.SegEnd _ t q.1.1 _ _ q.1.1) e)
      (Machine.SegEnd.ret _ _ _)
  exact (hu.node _ _ _ hx).1 _ _ (Tree.fs_val hsa)

end Ref

end SSA
