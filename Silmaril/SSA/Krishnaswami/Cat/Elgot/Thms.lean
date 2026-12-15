module

public import Silmaril.SSA.Krishnaswami.Cat.Elgot.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Cat.Elgot

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/Elgot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

namespace Model

variable {M : Model V}

section forms

variable {A B C : V} {X Y Z : M.Obj}

/-- (b): composition becomes sequencing. -/
theorem toK_comp (cX : Copow M M.I A X) (cY : Copow M M.I B Y) (cZ : Copow M M.I C Z) {Γ : V}
    (f : Γ ⟶ M.hom X Y) (g : Γ ⟶ M.hom Y Z) :
    toK cX cZ (M.comp f g) =
      M.Kd.bind (toK cX cY f) (M.Kd.reidx (fst Γ A ▷ B) (toK cY cZ g)) :=
  proof_toK_comp cX cY cZ f g

/-- (d): a copairing has the copairing of the Kleisli forms as its Kleisli form. -/
theorem toK_copair {A₁ A₂ : V} {X₁ X₂ : M.Obj} (c₁ : Copow M M.I A₁ X₁) (c₂ : Copow M M.I A₂ X₂)
    (cY : Copow M M.I B Y) {Γ : V} (g₁ : Γ ⟶ M.hom X₁ Y) (g₂ : Γ ⟶ M.hom X₂ Y) :
    toK (c₁.sum c₂) cY (M.copair g₁ g₂) = M.Kd.case (toK c₁ cY g₁) (toK c₂ cY g₂) :=
  proof_toK_copair c₁ c₂ cY g₁ g₂

/-- (d): the left injection has Kleisli form `⌈ιl π₂⌉`. -/
theorem toK_inl {A₁ A₂ : V} {X₁ X₂ : M.Obj} (c₁ : Copow M M.I A₁ X₁) (c₂ : Copow M M.I A₂ X₂)
    (Γ : V) :
    toK c₁ (c₁.sum c₂) (toUnit Γ ≫ M.cinl X₁ X₂) =
      M.Kd.pure (snd Γ A₁ ≫ Distributive.inl A₁ A₂) :=
  proof_toK_inl c₁ c₂ Γ

theorem toK_inr {A₁ A₂ : V} {X₁ X₂ : M.Obj} (c₁ : Copow M M.I A₁ X₁) (c₂ : Copow M M.I A₂ X₂)
    (Γ : V) :
    toK c₂ (c₁.sum c₂) (toUnit Γ ≫ M.cinr X₁ X₂) =
      M.Kd.pure (snd Γ A₂ ≫ Distributive.inr A₁ A₂) :=
  proof_toK_inr c₁ c₂ Γ

end forms

section iteration

variable {A A' B B' : V} {X X' Y Y' : M.Obj} (IT : IterOn M.Kd)

theorem toK_it (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ : V}
    (t : Γ ⟶ M.hom X (M.coprod Y X)) :
    toK cX cY (it IT cX cY t) = IT.iter (toK cX (cY.sum cX) t) :=
  proof_toK_it IT cX cY t

/-- `it` commutes with reindexing, by (F5). -/
theorem reidx_it (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ' Γ : V} (u : Γ' ⟶ Γ)
    (t : Γ ⟶ M.hom X (M.coprod Y X)) : u ≫ it IT cX cY t = it IT cX cY (u ≫ t) := by
  apply toK_injective cX cY
  rw [toK_reidx, toK_it, toK_it, toK_reidx, IT.reidx_iter]

/-- The fixpoint law, from (E1). -/
theorem it_fix (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ : V}
    (t : Γ ⟶ M.hom X (M.coprod Y X)) :
    it IT cX cY t = M.comp t (M.copair (toUnit Γ ≫ M.id Y) (it IT cX cY t)) :=
  proof_it_fix IT cX cY t

/-- Naturality, from (E2). -/
theorem it_nat (cX : Copow M M.I A X) (cY : Copow M M.I B Y) (cY' : Copow M M.I B' Y') {Γ : V}
    (t : Γ ⟶ M.hom X (M.coprod Y X)) (u : Γ ⟶ M.hom Y Y') :
    M.comp (it IT cX cY t) u =
      it IT cX cY' (M.comp t (M.copair (M.comp u (toUnit Γ ≫ M.cinl Y' X))
        (toUnit Γ ≫ M.cinr Y' X))) :=
  proof_it_nat IT cX cY cY' t u

/-- The codiagonal law, from (E3). -/
theorem it_codiag (cX : Copow M M.I A X) (cY : Copow M M.I B Y) {Γ : V}
    (t : Γ ⟶ M.hom X (M.coprod (M.coprod Y X) X)) :
    it IT cX cY (it IT cX (cY.sum cX) t) =
      it IT cX cY (M.comp t (M.copair (toUnit Γ ≫ M.id (M.coprod Y X))
        (toUnit Γ ≫ M.cinr Y X))) :=
  proof_it_codiag IT cX cY t

/-- Uniformity, from (E4): the map `h` must have a pure Kleisli form. -/
theorem it_unif (cX : Copow M M.I A X) (cX' : Copow M M.I A' X') (cY : Copow M M.I B Y) {Γ : V}
    (h : Γ ⟶ M.hom X X') (w : Γ ⊗ A ⟶ A') (hw : toK cX cX' h = M.Kd.pure w)
    (t : Γ ⟶ M.hom X (M.coprod Y X)) (t' : Γ ⟶ M.hom X' (M.coprod Y X'))
    (hyp : M.comp t (M.copair (toUnit Γ ≫ M.cinl Y X') (M.comp h (toUnit Γ ≫ M.cinr Y X'))) =
      M.comp h t') :
    it IT cX cY t = M.comp h (it IT cX' cY t') :=
  proof_it_unif IT cX cX' cY h w hw t t' hyp

end iteration

end Model

end SSA
