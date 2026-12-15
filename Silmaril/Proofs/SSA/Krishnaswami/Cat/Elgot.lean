module

public import Silmaril.SSA.Krishnaswami.Cat.Elgot.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/Elgot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Model

variable {M : Model V}

section forms

variable {A B C : V} {X Y Z : M.Obj}

theorem proof_toK_comp (cX : Copow M M.I A X) (cY : Copow M M.I B Y) (cZ : Copow M M.I C Z) {Γ : V}
    (f : Γ ⟶ M.hom X Y) (g : Γ ⟶ M.hom Y Z) :
    toK cX cZ (M.comp f g) =
      M.Kd.bind (toK cX cY f) (M.Kd.reidx (fst Γ A ▷ B) (toK cY cZ g)) := by
  rw [← toK_reidx]
  have h1 : M.comp (cY.phi (Γ ⊗ A)) (M.cocur (toK cY cZ (fst Γ A ≫ g))) =
      M.comp (fst Γ A ≫ g) (cZ.phi (Γ ⊗ A)) := by
    rw [cY.phi_comp_cocur, cocur_toK]
  have e : ∀ {C' : V} {Z' : M.Obj} (cZ' : Copow M M.I C' Z') (f' : Γ ⟶ M.hom X Z'),
      toK cX cZ' f' = M.comp (snd Γ A ≫ cX.inn) (fst Γ A ≫ M.comp f' (cZ'.phi Γ)) :=
    fun _ _ => rfl
  show toK cX cZ (M.comp f g) = M.comp (toK cX cY f) (M.cocur (toK cY cZ (fst Γ A ≫ g)))
  rw [e, e]
  simp only [M.assoc, M.reidx_comp, Copow.reidx_phi, h1]

theorem proof_toK_copair {A₁ A₂ : V} {X₁ X₂ : M.Obj} (c₁ : Copow M M.I A₁ X₁) (c₂ : Copow M M.I A₂ X₂)
    (cY : Copow M M.I B Y) {Γ : V} (g₁ : Γ ⟶ M.hom X₁ Y) (g₂ : Γ ⟶ M.hom X₂ Y) :
    toK (c₁.sum c₂) cY (M.copair g₁ g₂) = M.Kd.case (toK c₁ cY g₁) (toK c₂ cY g₂) := by
  show _ = Distributive.case (toK c₁ cY g₁) (toK c₂ cY g₂)
  apply Distributive.case_ext
  · rw [Distributive.inl_case]
    simp only [toK, M.reidx_comp, M.assoc, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc,
      Copow.inl_sum_inn, comp_toUnit_assoc, cY.reidx_phi, M.comp_inl_copair_assoc]
  · rw [Distributive.inr_case]
    simp only [toK, M.reidx_comp, M.assoc, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc,
      Copow.inr_sum_inn, comp_toUnit_assoc, cY.reidx_phi, M.comp_inr_copair_assoc]

theorem proof_toK_inl {A₁ A₂ : V} {X₁ X₂ : M.Obj} (c₁ : Copow M M.I A₁ X₁) (c₂ : Copow M M.I A₂ X₂)
    (Γ : V) :
    toK c₁ (c₁.sum c₂) (toUnit Γ ≫ M.cinl X₁ X₂) =
      M.Kd.pure (snd Γ A₁ ≫ Distributive.inl A₁ A₂) := by
  show _ = (snd Γ A₁ ≫ Distributive.inl A₁ A₂) ≫ M.inn _ M.I
  rw [toK, Copow.phi, Copow.sum_cocur, M.inl_copair, c₁.inn_cocur, whiskerLeft_snd_assoc,
    Category.assoc]

theorem proof_toK_inr {A₁ A₂ : V} {X₁ X₂ : M.Obj} (c₁ : Copow M M.I A₁ X₁) (c₂ : Copow M M.I A₂ X₂)
    (Γ : V) :
    toK c₂ (c₁.sum c₂) (toUnit Γ ≫ M.cinr X₁ X₂) =
      M.Kd.pure (snd Γ A₂ ≫ Distributive.inr A₁ A₂) := by
  show _ = (snd Γ A₂ ≫ Distributive.inr A₁ A₂) ≫ M.inn _ M.I
  rw [toK, Copow.phi, Copow.sum_cocur, M.inr_copair, c₂.inn_cocur, whiskerLeft_snd_assoc,
    Category.assoc]

end forms

section iteration

variable {A A' B B' : V} {X X' Y Y' : M.Obj} (IT : IterOn M.Kd)

theorem proof_toK_it (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ : V}
    (t : Γ ⟶ M.hom X (M.coprod Y X)) :
    toK cX cY (it IT cX cY t) = IT.iter (toK cX (cY.sum cX) t) :=
  toK_ofK _ _ _

theorem proof_it_fix (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ : V}
    (t : Γ ⟶ M.hom X (M.coprod Y X)) :
    it IT cX cY t = M.comp t (M.copair (toUnit Γ ≫ M.id Y) (it IT cX cY t)) := by
  apply toK_injective cX cY
  rw [proof_toK_comp cX (cY.sum cX) cY, proof_toK_copair, toK_id, proof_toK_it, M.Kd.reidx_case, M.Kd.reidx_pure,
    whiskerRight_snd]
  exact IT.iter_fix _

theorem proof_it_nat (cX : Copow M M.I A X) (cY : Copow M M.I B Y) (cY' : Copow M M.I B' Y') {Γ : V}
    (t : Γ ⟶ M.hom X (M.coprod Y X)) (u : Γ ⟶ M.hom Y Y') :
    M.comp (it IT cX cY t) u =
      it IT cX cY' (M.comp t (M.copair (M.comp u (toUnit Γ ≫ M.cinl Y' X))
        (toUnit Γ ≫ M.cinr Y' X))) := by
  apply toK_injective cX cY'
  rw [proof_toK_comp cX cY cY', proof_toK_it, proof_toK_it, proof_toK_comp cX (cY.sum cX) (cY'.sum cX), proof_toK_copair,
    proof_toK_comp cY cY' (cY'.sum cX), proof_toK_inl, proof_toK_inr, IT.iter_bind]
  simp only [Distributive.whiskerRight_case, M.reidx_comp, M.reidx_cocur, Category.assoc,
    whiskerRight_snd_assoc]

theorem proof_it_codiag (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ : V}
    (t : Γ ⟶ M.hom X (M.coprod (M.coprod Y X) X)) :
    it IT cX cY (it IT cX (cY.sum cX) t) =
      it IT cX cY (M.comp t (M.copair (toUnit Γ ≫ M.id (M.coprod Y X))
        (toUnit Γ ≫ M.cinr Y X))) := by
  apply toK_injective cX cY
  rw [proof_toK_it, proof_toK_it, proof_toK_it, proof_toK_comp cX ((cY.sum cX).sum cX) (cY.sum cX), proof_toK_copair, toK_id,
    proof_toK_inr, IT.iter_codiag, M.Kd.case_pure, M.Kd.reidx_pure, Distributive.whiskerRight_case,
    whiskerRight_snd, whiskerRight_snd_assoc]

theorem proof_it_unif (cX : Copow M M.I A X) (cX' : Copow M M.I A' X') (cY : Copow M M.I B Y) {Γ : V}
    (h : Γ ⟶ M.hom X X') (w : Γ ⊗ A ⟶ A') (hw : toK cX cX' h = M.Kd.pure w)
    (t : Γ ⟶ M.hom X (M.coprod Y X)) (t' : Γ ⟶ M.hom X' (M.coprod Y X'))
    (hyp : M.comp t (M.copair (toUnit Γ ≫ M.cinl Y X') (M.comp h (toUnit Γ ≫ M.cinr Y X'))) =
      M.comp h t') :
    it IT cX cY t = M.comp h (it IT cX' cY t') := by
  have e : ∀ {C : V} (k : M.Kd.Hom (Γ ⊗ A') C),
      M.Kd.bind (M.Kd.pure w) (M.Kd.reidx (fst Γ A ▷ A') k) = M.Kd.reidx (lift (fst Γ A) w) k := by
    intro C k
    rw [M.Kd.pure_bind, M.Kd.reidx_reidx, lift_whiskerRight, Category.id_comp]
  have key := congrArg (toK cX (cY.sum cX')) hyp
  rw [proof_toK_comp cX (cY.sum cX) (cY.sum cX'), proof_toK_copair, proof_toK_inl, proof_toK_comp cX cX' (cY.sum cX'), hw,
    proof_toK_inr, proof_toK_comp cX cX' (cY.sum cX'), hw, e, e, M.Kd.reidx_pure, M.Kd.reidx_case,
    M.Kd.reidx_pure, M.Kd.reidx_pure, whiskerRight_snd_assoc] at key
  apply toK_injective cX cY
  rw [proof_toK_it, proof_toK_comp cX cX' cY, hw, proof_toK_it, e]
  refine IT.iter_unif w _ _ ?_
  rw [← key]
  congr 3
  simp

end iteration

end Model

end SSA
