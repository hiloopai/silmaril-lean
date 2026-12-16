module

public import Silmaril.SSA.StrongIndexed.Isomorphism.Defs

public section

namespace Silmaril.SSA.StrongIndexed.Proofs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Distributive Model StrongMonad IndexedFreyd)

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {M : Model V} {T : StrongMonad V} (e : M.Kd.Equiv T.toIndexedFreyd) {Δ A B : V}

private theorem target_comp (f : T.toIndexedFreyd.Hom Δ A) (g : T.toIndexedFreyd.Hom A B) :
    T.toIndexedFreyd.comp f g = f ≫ T.ext g := by
  have h := T.toFreyd.toIndexed_toFreyd_comp f g
  change T.toFreyd.toIndexed.bind f (T.toFreyd.toIndexed.reidx (snd Δ A) g) = _ at h
  erw [T.toFreyd_toIndexed_reidx, T.toFreyd_toIndexed_bind] at h
  exact h

private theorem target_act (Γ : V) (f : T.toIndexedFreyd.Hom Δ A) :
    T.toIndexedFreyd.act Γ f = Γ ◁ f ≫ T.str Γ A := by
  have h := T.toFreyd.toIndexed_toFreyd_act Γ f
  change T.toFreyd.toIndexed.bind (T.toFreyd.toIndexed.reidx (snd Γ Δ) f)
    (T.ret (fst Γ Δ ▷ A)) = _ at h
  erw [T.toFreyd_toIndexed_reidx, T.toFreyd_toIndexed_bind] at h
  exact h

theorem component_unit (A : V) : (direct M).unit A ≫ component e A = T.unit A := by
  have h := e.fwd_pure (𝟙 A)
  erw [fwd_eq, StrongIndexed.pure_eq, ← StrongMonad.unit_eq_ret, T.toIndexedFreyd_pure,
    Category.id_comp] at h
  exact h

theorem component_ext (g : M.Kd.Hom A B) :
    (direct M).ext g ≫ component e B = component e A ≫ T.ext (g ≫ component e B) := by
  let f : M.Kd.Hom ((direct M).obj A) A := 𝟙 _
  have h : e.fwd (M.Kd.comp f g) = T.toIndexedFreyd.comp (e.fwd f) (e.fwd g) := by
    rw [IndexedFreyd.comp, e.fwd_bind, e.fwd_reidx]; rfl
  erw [target_comp, fwd_eq, StrongIndexed.comp_eq, fwd_eq e g] at h
  unfold f at h
  erw [Category.id_comp] at h
  exact h

theorem component_natural (f : A ⟶ B) :
    (direct M).map f ≫ component e B = component e A ≫ T.map f := by
  have h := component_ext e ((direct M).ret f)
  erw [StrongMonad.ext_ret, StrongMonad.ret, Category.assoc, component_unit, ← T.map_eq_ext] at h
  exact h

theorem component_mul (A : V) :
    (direct M).μ.app A ≫ component e A =
      ((direct M).map (component e A) ≫ component e (T.obj A)) ≫ T.μ.app A := by
  have h := component_ext e (𝟙 ((direct M).obj A) : M.Kd.Hom _ A)
  erw [Category.id_comp, StrongMonad.ext, CategoryTheory.Functor.map_id, Category.id_comp] at h
  erw [component_natural, Category.assoc]
  exact h

theorem component_strength (Γ A : V) :
    (direct M).str Γ A ≫ component e (Γ ⊗ A) = Γ ◁ component e A ≫ T.str Γ A := by
  let f : M.Kd.Hom ((direct M).obj A) A := 𝟙 _
  have h : e.fwd (M.Kd.act Γ f) = T.toIndexedFreyd.act Γ (e.fwd f) := by
    rw [IndexedFreyd.act, e.fwd_bind, e.fwd_reidx, e.fwd_pure]; rfl
  erw [target_act, fwd_eq] at h
  exact h

open scoped _root_.SSA

theorem component_dagger {L : _root_.SSA.StrongElgotMonad V}
    (e : M.Kd.Equiv L.toStrongMonad.toIndexedFreyd) (it : _root_.SSA.IterOn M.Kd)
    (pres : ∀ {Γ X Y : V} (g : M.Kd.Hom (Γ ⊗ X) (Y ⊕ₒ X)),
      e.fwd (it.iter g) = L.toIndexedElgotFreyd.iter (e.fwd g))
    (f : M.Kd.Hom A (B ⊕ₒ A)) :
    (withIteration M it).dagger f ≫ component e B =
      L.dagger (f ≫ component e (B ⊕ₒ A)) := by
  erw [← fwd_eq, ← fwd_eq]
  change e.fwd (M.Kd.reidx (lift (toUnit A) (𝟙 A)) (it.iter (M.Kd.reidx (snd (𝟙_ V) A) f))) = _
  rw [e.fwd_reidx, pres, e.fwd_reidx]
  have h := L.toElgotFreyd.toIndexed_toElgotFreyd_dagger (e.fwd f)
  erw [L.toElgotFreyd.toIndexed.toElgotFreyd_dagger, L.toStrongMonad.toFreyd_toIndexed_reidx,
    L.toElgotFreyd_toIndexed_iter, L.toStrongMonad.toFreyd_toIndexed_reidx] at h
  exact h

end Silmaril.SSA.StrongIndexed.Proofs
