module

public import Silmaril.SSA.Krishnaswami.Cat.IndexedFreyd.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Cat/HEqCongr.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Congruence for heterogeneous equality

The interpretation of a data type `A` of λ_iter and the interpretation of the EEC† type `ofTy A`
are equal objects of `V`, but only propositionally: each is defined by recursion on its own
syntax.  Statements that compare the two semantics (`SSA/Trans/Fragments.lean`, proofs.md §8.9)
are therefore heterogeneous equalities `HEq f f'` between maps whose sources and targets are
propositionally equal objects.

This file has the congruence rules that such proofs use: each operation on maps of `V` and
each operation of an indexed Freyd category sends heterogeneously equal arguments to heterogeneously
equal results.  Every proof is `subst` followed by `rfl`.
-/

@[expose] public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V]

namespace HEqC

theorem comp {X X' Y Y' Z Z' : V} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (hf : HEq f f') {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hX hY hZ; rw [eq_of_heq hf, eq_of_heq hg]

theorem id {X X' : V} (hX : X = X') : HEq (𝟙 X) (𝟙 X') := by
  subst hX; rfl

/-- A heterogeneous equality of maps, with the transport written out. -/
theorem eq_eqToHom {X X' Y Y' : V} (hX : X = X') (hY : Y' = Y) {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : HEq f g) : f = eqToHom hX ≫ g ≫ eqToHom hY := by
  subst hX hY; simp [eq_of_heq h]

variable [CartesianMonoidalCategory V]

theorem tensor_eq {X X' Y Y' : V} (hX : X = X') (hY : Y = Y') : X ⊗ Y = X' ⊗ Y' := by
  subst hX hY; rfl

theorem toUnit {X X' : V} (hX : X = X') : HEq (toUnit X) (toUnit X') := by
  subst hX; rfl

theorem fst {X X' Y Y' : V} (hX : X = X') (hY : Y = Y') : HEq (fst X Y) (fst X' Y') := by
  subst hX hY; rfl

theorem snd {X X' Y Y' : V} (hX : X = X') (hY : Y = Y') : HEq (snd X Y) (snd X' Y') := by
  subst hX hY; rfl

theorem lift {X X' Y Y' Z Z' : V} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (hf : HEq f f') {g : X ⟶ Z} {g' : X' ⟶ Z'} (hg : HEq g g') :
    HEq (lift f g) (lift f' g') := by
  subst hX hY hZ; rw [eq_of_heq hf, eq_of_heq hg]

theorem whiskerRight {X X' Y Y' Z Z' : V} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (hf : HEq f f') : HEq (f ▷ Z) (f' ▷ Z') := by
  subst hX hY hZ; rw [eq_of_heq hf]

theorem whiskerLeft {X X' Y Y' Z Z' : V} (hX : X = X') (hY : Y = Y') (hZ : Z = Z') {f : Y ⟶ Z}
    {f' : Y' ⟶ Z'} (hf : HEq f f') : HEq (X ◁ f) (X' ◁ f') := by
  subst hX hY hZ; rw [eq_of_heq hf]

variable [Distributive V]

theorem sum_eq {X X' Y Y' : V} (hX : X = X') (hY : Y = Y') : (X ⊕ₒ Y) = (X' ⊕ₒ Y') := by
  subst hX hY; rfl

theorem inl {A A' B B' : V} (hA : A = A') (hB : B = B') :
    HEq (Distributive.inl A B) (Distributive.inl A' B') := by
  subst hA hB; rfl

theorem inr {A A' B B' : V} (hA : A = A') (hB : B = B') :
    HEq (Distributive.inr A B) (Distributive.inr A' B') := by
  subst hA hB; rfl

theorem case {Δ Δ' A A' B B' C C' : V} (hΔ : Δ = Δ') (hA : A = A') (hB : B = B') (hC : C = C')
    {f : Δ ⊗ A ⟶ C} {f' : Δ' ⊗ A' ⟶ C'} (hf : HEq f f') {g : Δ ⊗ B ⟶ C} {g' : Δ' ⊗ B' ⟶ C'}
    (hg : HEq g g') : HEq (Distributive.case f g) (Distributive.case f' g') := by
  subst hΔ hA hB hC; rw [eq_of_heq hf, eq_of_heq hg]

theorem abort {Δ Δ' C C' : V} (hΔ : Δ = Δ') (hC : C = C') :
    HEq (Distributive.abort : Δ ⊗ 𝟘_ V ⟶ C) (Distributive.abort : Δ' ⊗ 𝟘_ V ⟶ C') := by
  subst hΔ hC; rfl

end HEqC

variable [CartesianMonoidalCategory V] [Distributive V]

namespace IndexedFreyd

variable (K : IndexedFreyd.{w} V)

theorem pure_heq {Δ Δ' A A' : V} (hΔ : Δ = Δ') (hA : A = A') {v : Δ ⟶ A} {v' : Δ' ⟶ A'}
    (hv : HEq v v') : HEq (K.pure v) (K.pure v') := by
  subst hΔ hA; rw [eq_of_heq hv]

theorem reidx_heq {Δ₁ Δ₁' Δ Δ' A A' : V} (h₁ : Δ₁ = Δ₁') (hΔ : Δ = Δ') (hA : A = A')
    {u : Δ₁ ⟶ Δ} {u' : Δ₁' ⟶ Δ'} (hu : HEq u u') {f : K.Hom Δ A} {f' : K.Hom Δ' A'}
    (hf : HEq f f') : HEq (K.reidx u f) (K.reidx u' f') := by
  subst h₁ hΔ hA; rw [eq_of_heq hu, eq_of_heq hf]

theorem bind_heq {Δ Δ' A A' B B' : V} (hΔ : Δ = Δ') (hA : A = A') (hB : B = B')
    {f : K.Hom Δ A} {f' : K.Hom Δ' A'} (hf : HEq f f') {g : K.Hom (Δ ⊗ A) B}
    {g' : K.Hom (Δ' ⊗ A') B'} (hg : HEq g g') : HEq (K.bind f g) (K.bind f' g') := by
  subst hΔ hA hB; rw [eq_of_heq hf, eq_of_heq hg]

theorem case_heq {Δ Δ' A A' B B' C C' : V} (hΔ : Δ = Δ') (hA : A = A') (hB : B = B')
    (hC : C = C') {f : K.Hom (Δ ⊗ A) C} {f' : K.Hom (Δ' ⊗ A') C'} (hf : HEq f f')
    {g : K.Hom (Δ ⊗ B) C} {g' : K.Hom (Δ' ⊗ B') C'} (hg : HEq g g') :
    HEq (K.case f g) (K.case f' g') := by
  subst hΔ hA hB hC; rw [eq_of_heq hf, eq_of_heq hg]

theorem abort_heq {Δ Δ' C C' : V} (hΔ : Δ = Δ') (hC : C = C') :
    HEq (K.abort : K.Hom (Δ ⊗ 𝟘_ V) C) (K.abort : K.Hom (Δ' ⊗ 𝟘_ V) C') := by
  subst hΔ hC; rfl

end IndexedFreyd

namespace IndexedElgotFreyd

variable (K : IndexedElgotFreyd.{w} V)

theorem iter_heq {Δ Δ' A A' B B' : V} (hΔ : Δ = Δ') (hA : A = A') (hB : B = B')
    {g : K.Hom (Δ ⊗ A) (B ⊕ₒ A)} {g' : K.Hom (Δ' ⊗ A') (B' ⊕ₒ A')} (hg : HEq g g') :
    HEq (K.iter g) (K.iter g') := by
  subst hΔ hA hB; rw [eq_of_heq hg]

end IndexedElgotFreyd

end SSA
