module

public import Silmaril.SSA.Krishnaswami.EEC.DualSem.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/EEC/DualSem.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

section HEqVDef

variable {V : Type u} [Category.{v} V]

namespace HEqV

variable {X Y Z X' Y' Z' : V}

theorem proof_comp {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (hf : HEqV f f')
    (hg : HEqV g g') : HEqV (f ≫ g) (f' ≫ g') := by
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain ⟨-, rfl, hg⟩ := hg
  cases hf; cases hg
  exact .rfl

end HEqV

end HEqVDef

section HEqVCartesian

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]

namespace HEqV

variable {X Y Z X' Y' Z' : V}

theorem proof_lift {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : X ⟶ Z} {g' : X' ⟶ Z'} (hf : HEqV f f')
    (hg : HEqV g g') : HEqV (lift f g) (lift f' g') := by
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain ⟨-, rfl, hg⟩ := hg
  cases hf; cases hg
  exact .rfl

end HEqV

end HEqVCartesian

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace HEqV

variable {X Y Z X' Y' Z' : V}

theorem proof_case {C C' : V} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') {f : X ⊗ Y ⟶ C}
    {f' : X' ⊗ Y' ⟶ C'} {g : X ⊗ Z ⟶ C} {g' : X' ⊗ Z' ⟶ C'} (hf : HEqV f f')
    (hg : HEqV g g') : HEqV (Distributive.case f g) (Distributive.case f' g') := by
  subst hX; subst hY; subst hZ
  obtain ⟨-, rfl, hf⟩ := hf
  obtain ⟨-, -, hg⟩ := hg
  cases hf; cases hg
  exact .rfl

end HEqV

namespace Model

namespace HEqC

variable {M : Model V} {Γ Γ' : V} {P Q R P' Q' R' : M.Obj}

protected theorem proof_rfl {f : Γ ⟶ M.hom P Q} : M.HEqC f f := ⟨rfl, rfl, rfl, HEq.rfl⟩

theorem proof_comp {f : Γ ⟶ M.hom P Q} {f' : Γ' ⟶ M.hom P' Q'} {g : Γ ⟶ M.hom Q R}
    {g' : Γ' ⟶ M.hom Q' R'} (hf : M.HEqC f f') (hg : M.HEqC g g') :
    M.HEqC (M.comp f g) (M.comp f' g') := by
  obtain ⟨rfl, rfl, rfl, hf⟩ := hf
  obtain ⟨-, -, rfl, hg⟩ := hg
  cases hf; cases hg
  exact .proof_rfl

theorem proof_precomp {X X' : V} {u : X ⟶ Γ} {u' : X' ⟶ Γ'} {f : Γ ⟶ M.hom P Q}
    {f' : Γ' ⟶ M.hom P' Q'} (hu : HEqV u u') (hf : M.HEqC f f') :
    M.HEqC (u ≫ f) (u' ≫ f') := by
  obtain ⟨rfl, rfl, rfl, hf⟩ := hf
  obtain ⟨rfl, -, hu⟩ := hu
  cases hf; cases hu
  exact .proof_rfl

theorem proof_pair {f : Γ ⟶ M.hom P Q} {f' : Γ' ⟶ M.hom P' Q'} {g : Γ ⟶ M.hom P R}
    {g' : Γ' ⟶ M.hom P' R'} (hf : M.HEqC f f') (hg : M.HEqC g g') :
    M.HEqC (M.pair f g) (M.pair f' g') := by
  obtain ⟨rfl, rfl, rfl, hf⟩ := hf
  obtain ⟨-, -, rfl, hg⟩ := hg
  cases hf; cases hg
  exact .proof_rfl

theorem proof_copair {f : Γ ⟶ M.hom P R} {f' : Γ' ⟶ M.hom P' R'} {g : Γ ⟶ M.hom Q R}
    {g' : Γ' ⟶ M.hom Q' R'} (hf : M.HEqC f f') (hg : M.HEqC g g') :
    M.HEqC (M.copair f g) (M.copair f' g') := by
  obtain ⟨rfl, rfl, rfl, hf⟩ := hf
  obtain ⟨-, rfl, -, hg⟩ := hg
  cases hf; cases hg
  exact .proof_rfl

theorem proof_cur {A A' : V} (hΓ : Γ = Γ') (hA : A = A') {f : Γ ⊗ A ⟶ M.hom P Q}
    {f' : Γ' ⊗ A' ⟶ M.hom P' Q'} (hf : M.HEqC f f') : M.HEqC (M.cur f) (M.cur f') := by
  subst hΓ; subst hA
  obtain ⟨-, rfl, rfl, hf⟩ := hf
  cases hf
  exact .proof_rfl

theorem proof_cocur {A A' : V} (hΓ : Γ = Γ') (hA : A = A') {f : Γ ⊗ A ⟶ M.hom P Q}
    {f' : Γ' ⊗ A' ⟶ M.hom P' Q'} (hf : M.HEqC f f') : M.HEqC (M.cocur f) (M.cocur f') := by
  subst hΓ; subst hA
  obtain ⟨-, rfl, rfl, hf⟩ := hf
  cases hf
  exact .proof_rfl

theorem proof_case {A A' B B' : V} (hΓ : Γ = Γ') (hA : A = A') (hB : B = B')
    {f : Γ ⊗ A ⟶ M.hom P Q} {f' : Γ' ⊗ A' ⟶ M.hom P' Q'} {g : Γ ⊗ B ⟶ M.hom P Q}
    {g' : Γ' ⊗ B' ⟶ M.hom P' Q'} (hf : M.HEqC f f') (hg : M.HEqC g g') :
    M.HEqC (Distributive.case f g) (Distributive.case f' g') := by
  subst hΓ; subst hA; subst hB
  obtain ⟨-, rfl, rfl, hf⟩ := hf
  obtain ⟨-, -, -, hg⟩ := hg
  cases hf; cases hg
  exact .proof_rfl

theorem proof_it (IT : IterOn M.Kd) {A A' B B' : V} {X X' Y Y' : M.Obj} (hA : A = A') (hB : B = B')
    (hY : Y = Y') {cX : Copow M M.I A X} {cX' : Copow M M.I A' X'} {cY : Copow M M.I B Y}
    {cY' : Copow M M.I B' Y'} (hcX : HEq cX cX') (hcY : HEq cY cY')
    {t : Γ ⟶ M.hom X (M.coprod Y X)} {t' : Γ' ⟶ M.hom X' (M.coprod Y' X')}
    (ht : M.HEqC t t') : M.HEqC (Model.it IT cX cY t) (Model.it IT cX' cY' t') := by
  subst hA; subst hB; subst hY
  obtain ⟨rfl, rfl, -, ht⟩ := ht
  cases hcX; cases hcY; cases ht
  exact .proof_rfl

end HEqC

theorem Copow.proof_free_heq (M : Model V) (P : M.Obj) {A A' : V} (h : A = A') :
    HEq (Copow.free M P A) (Copow.free M P A') := by
  subst h; rfl

theorem Copow.proof_sum_heq {M : Model V} {P : M.Obj} {A₁ A₁' A₂ A₂' : V} {X₁ X₁' X₂ X₂' : M.Obj}
    (hA₁ : A₁ = A₁') (hA₂ : A₂ = A₂') (hX₁ : X₁ = X₁') (hX₂ : X₂ = X₂')
    {c₁ : Copow M P A₁ X₁} {c₁' : Copow M P A₁' X₁'} {c₂ : Copow M P A₂ X₂}
    {c₂' : Copow M P A₂' X₂'} (h₁ : HEq c₁ c₁') (h₂ : HEq c₂ c₂') :
    HEq (c₁.sum c₂) (c₁'.sum c₂') := by
  subst hA₁; subst hA₂; subst hX₁; subst hX₂
  cases h₁; cases h₂; rfl

end Model

namespace ElgotModel

@[local simp] theorem proof_dual_toModel (M : ElgotModel V) : M.dual.toModel = M.toModel.dual := rfl

@[local simp] theorem proof_dual_itD (M : ElgotModel V) : M.dual.itD = M.itL := rfl

@[local simp] theorem proof_dual_itL (M : ElgotModel V) : M.dual.itL = M.itD := rfl

end ElgotModel

namespace EEC

section Types

variable {B : Type}

theorem proof_vty_ofTy (M : Model V) (base : B → V) : (A : Ty B) → vty M base (ofTy A) = A.interp base
  | .base _ => rfl
  | .unit => rfl
  | .prod A A' => by
    show vty M base (ofTy A) ⊗ vty M base (ofTy A') = A.interp base ⊗ A'.interp base
    rw [proof_vty_ofTy M base A, proof_vty_ofTy M base A']
  | .zero => rfl
  | .sum A A' => by
    show (vty M base (ofTy A) ⊕ₒ vty M base (ofTy A')) = (A.interp base ⊕ₒ A'.interp base)
    rw [proof_vty_ofTy M base A, proof_vty_ofTy M base A']

mutual
theorem proof_vty_dual (M : Model V) (base : B → V) : (A : VTy B) → vty M.dual base A = vty M base A.dv
  | .base _ => rfl
  | .unit => rfl
  | .prod A A' => by
    show vty M.dual base A ⊗ vty M.dual base A' = vty M base A.dv ⊗ vty M base A'.dv
    rw [proof_vty_dual M base A, proof_vty_dual M base A']
  | .zero => rfl
  | .sum A A' => by
    show (vty M.dual base A ⊕ₒ vty M.dual base A') = (vty M base A.dv ⊕ₒ vty M base A'.dv)
    rw [proof_vty_dual M base A, proof_vty_dual M base A']
  | .lolli P Q => by
    show M.hom (cty M.dual base Q) (cty M.dual base P) = M.hom (cty M base Q.dc) (cty M base P.dc)
    rw [proof_cty_dual M base P, proof_cty_dual M base Q]
theorem proof_cty_dual (M : Model V) (base : B → V) :
    (P : CTy B) → (cty M.dual base P : M.Obj) = cty M base P.dc
  | .ans => rfl
  | .one => rfl
  | .tensor A P => by
    show M.pow (vty M.dual base A) (cty M.dual base P) = M.pow (vty M base A.dv) (cty M base P.dc)
    rw [proof_vty_dual M base A, proof_cty_dual M base P]
  | .arr A P => by
    show M.cop (vty M.dual base A) (cty M.dual base P) = M.cop (vty M base A.dv) (cty M base P.dc)
    rw [proof_vty_dual M base A, proof_cty_dual M base P]
  | .with_ P Q => by
    show M.coprod (cty M.dual base P) (cty M.dual base Q) =
      M.coprod (cty M base P.dc) (cty M base Q.dc)
    rw [proof_cty_dual M base P, proof_cty_dual M base Q]
  | .top => rfl
  | .oplus P Q => by
    show M.prod (cty M.dual base P) (cty M.dual base Q) =
      M.prod (cty M base P.dc) (cty M base Q.dc)
    rw [proof_cty_dual M base P, proof_cty_dual M base Q]
  | .empty => rfl
end

theorem proof_retCopow_dual (M : Model V) (base : B → V) :
    (S : RTy B) → HEq (retCopow M.dual base S) (labCopow M base S.dl)
  | .ret A => Model.Copow.proof_free_heq M.dual M.dual.I (proof_vty_dual M base A)
  | .oplus S S' =>
    Model.Copow.proof_sum_heq (M := M.dual)
      ((proof_vty_dual M base S.car).trans (congrArg (vty M base) S.dl_car.symm))
      ((proof_vty_dual M base S'.car).trans (congrArg (vty M base) S'.dl_car.symm))
      ((proof_cty_dual M base S.toC).trans (congrArg (cty M base) S.dl_toC.symm))
      ((proof_cty_dual M base S'.toC).trans (congrArg (cty M base) S'.dl_toC.symm))
      (proof_retCopow_dual M base S) (proof_retCopow_dual M base S')
  | .empty => HEq.rfl

theorem proof_labCopow_dual (M : Model V) (base : B → V) :
    (L : LTy B) → HEq (labCopow M.dual base L) (retCopow M base L.dr)
  | .arr A => Model.Copow.proof_free_heq M M.I (proof_vty_dual M base A)
  | .with_ L L' =>
    Model.Copow.proof_sum_heq (M := M)
      ((proof_vty_dual M base L.car).trans (congrArg (vty M base) L.dr_car.symm))
      ((proof_vty_dual M base L'.car).trans (congrArg (vty M base) L'.dr_car.symm))
      ((proof_cty_dual M base L.toC).trans (congrArg (cty M base) L.dr_toC.symm))
      ((proof_cty_dual M base L'.toC).trans (congrArg (cty M base) L'.dr_toC.symm))
      (proof_labCopow_dual M base L) (proof_labCopow_dual M base L')
  | .top => HEq.rfl

end Types

namespace Interp

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

theorem proof_ext_heq {I J : Interp S M} (hb : I.base = J.base)
    (hp : ∀ p, HEq (I.pop p) (J.pop p)) (hd : ∀ f, HEq (I.eopD f) (J.eopD f))
    (hl : ∀ f, HEq (I.eopL f) (J.eopL f)) : I = J := by
  cases I; cases J
  cases hb
  congr 1
  · funext p; exact eq_of_heq (hp p)
  · funext f; exact eq_of_heq (hd f)
  · funext f; exact eq_of_heq (hl f)

end Interp

end EEC

end SSA
