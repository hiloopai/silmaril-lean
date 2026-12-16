module

public import Silmaril.SSA.StrongIndexed.Closed.Defs

public section

namespace Silmaril.SSA.StrongIndexed.Closed.Proofs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (StrongMonad)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V]
variable {T : StrongMonad V} {Γ Δ X : V} {P Q R : T.toMonad.Algebra}

theorem extend_unit (f : Γ ⊗ X ⟶ Q.A) : Γ ◁ T.unit X ≫ extend Q f = f := by
  rw [extend, T.whiskerLeft_unit_str_assoc, T.unit_map_assoc, StrongMonad.unit, Q.unit, Category.comp_id]

theorem extend_linear (f : Γ ⊗ X ⟶ Q.A) : Linear (T.toMonad.free.obj X) Q (extend Q f) := by
  change Γ ◁ T.μ.app X ≫ extend Q f = extend Q (extend Q f)
  rw [extend, ← Category.assoc, T.str_mu, Category.assoc, Category.assoc,
    ← T.mu_naturality_assoc, Q.assoc, extend]
  simp only [Functor.map_comp, Category.assoc]

theorem linear_extend (f : Arr Γ (T.toMonad.free.obj X) Q) :
    extend Q (Γ ◁ T.unit X ≫ f.val) = f.val := by
  have h : Γ ◁ T.μ.app X ≫ f.val = extend Q f.val := f.property
  erw [extend, Functor.map_comp_assoc, ← T.whiskerLeft_map_str_assoc, ← extend, ← h,
    ← whiskerLeft_comp_assoc, StrongMonad.unit, T.right_unit, whiskerLeft_id, Category.id_comp]

theorem reidx_extend (u : Δ ⟶ Γ) (f : Γ ⊗ X ⟶ Q.A) :
    u ▷ _ ≫ extend Q f = extend Q (u ▷ _ ≫ f) := by
  rw [extend, T.whiskerRight_str_assoc, extend, Functor.map_comp_assoc]

theorem reidx_linear (u : Δ ⟶ Γ) {f : Γ ⊗ P.A ⟶ Q.A} (h : Linear P Q f) :
    Linear P Q (u ▷ _ ≫ f) := by
  rw [Linear, whisker_exchange_assoc, ← reidx_extend, h]

theorem const_linear (f : P ⟶ Q) : Linear P Q (snd Γ P.A ≫ f.f) := by
  rw [Linear, extend, Functor.map_comp_assoc, f.h, whiskerLeft_snd_assoc,
    ← whiskerRight_toUnit_comp_leftUnitor_hom Γ P.A, Functor.map_comp_assoc,
    ← T.whiskerRight_str_assoc, ← Category.assoc (T.str ..), T.str_leftUnitor,
    ← Category.assoc (toUnit Γ ▷ _), whiskerRight_toUnit_comp_leftUnitor_hom]

theorem extend_nest (f : Δ ⊗ X ⟶ Q.A) (g : Γ ⊗ Q.A ⟶ R.A) (h : Linear Q R g) :
    extend R (nest f g) = nest (extend Q f) g := by
  unfold nest extend
  rw [Functor.map_comp_assoc, Functor.map_comp_assoc, ← Category.assoc, T.str_associator,
    Category.assoc, Category.assoc, ← T.whiskerLeft_map_str_assoc, ← extend, ← h,
    whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]

theorem nest_linear (f : Arr Δ P Q) (g : Arr Γ Q R) : Linear P R (nest f.val g.val) := by
  rw [Linear, extend_nest _ _ g.property, nest, nest, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, f.property]

theorem seq_linear (f : Arr Γ P Q) (g : Arr Γ Q R) : Linear P R (seq f.val g.val) := by
  have h : lift (𝟙 Γ) (𝟙 Γ) ▷ P.A ≫ (α_ Γ Γ P.A).hom = lift (fst Γ P.A) (𝟙 _) := by
    ext <;> simp
  simpa [nest, seq, ← Category.assoc, h] using
    reidx_linear (lift (𝟙 Γ) (𝟙 Γ)) (nest_linear f g)

end Silmaril.SSA.StrongIndexed.Closed.Proofs
