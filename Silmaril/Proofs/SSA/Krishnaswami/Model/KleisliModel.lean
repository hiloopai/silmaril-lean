module

public import Silmaril.SSA.Krishnaswami.Model.KleisliModel.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/KleisliModel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

open TypeMonad

namespace KleisliModel

open TypeModel (hom_ext' congr_app)

section Monad

variable (T : Monad (Type u))

theorem proof_copFree_freeCop (A : Type u) :
    (copFree T A).comp (freeCop T A) = Alg.Hom.id (Alg.cop A (Alg.free T PUnit)) :=
  Alg.cop_ext fun a => Alg.free_ext fun _ => by
    change freeCop T A (copFree T A (Alg.inn a (Alg.free T PUnit) (star T))) =
      Alg.inn a (Alg.free T PUnit) (star T)
    rw [copFree_inn_star, freeCop_eta]

theorem proof_cocur_copFree {A B : Type u}
    (G : A → Alg.Hom (Alg.free T PUnit) (Alg.cop B (Alg.free T PUnit))) :
    (Alg.cocur G).comp (copFree T B) =
      (copFree T A).comp ((Alg.free T B).lift fun a => copFree T B (G a (star T))) :=
  Alg.cop_ext fun a => Alg.free_ext fun _ => by
    change copFree T B (Alg.cocur G (Alg.inn a (Alg.free T PUnit) (star T))) =
      (Alg.free T B).lift (fun a => copFree T B (G a (star T)))
        (copFree T A (Alg.inn a (Alg.free T PUnit) (star T)))
    rw [copFree_inn_star, Alg.lift_eta]
    exact congrArg (copFree T B) (Alg.Hom.congr_apply (Alg.inn_cocur G a) (star T))

theorem proof_kdInv_kdFwd {Δ A : Type u}
    (f : Δ ⟶ Alg.Hom (Alg.free T PUnit) (Alg.cop A (Alg.free T PUnit))) :
    kdInv T (kdFwd T f) = f :=
  hom_ext' fun δ => Alg.free_ext fun _ => by
    change (Alg.cop A (Alg.free T PUnit)).lift
      (fun _ : PUnit => freeCop T A (copFree T A (f δ (star T)))) (star T) = f δ (star T)
    rw [star, Alg.lift_eta]
    exact Alg.Hom.congr_apply (proof_copFree_freeCop T A) _

theorem proof_kdFwd_kdInv {Δ A : Type u} (k : Δ ⟶ T.obj A) : kdFwd T (kdInv T k) = k :=
  hom_ext' fun δ => by
    change copFree T A ((Alg.cop A (Alg.free T PUnit)).lift
      (fun _ : PUnit => freeCop T A (k δ)) (star T)) = k δ
    rw [star, Alg.lift_eta]
    exact Alg.Hom.congr_apply (freeCop_copFree T A) _

end Monad

theorem proof_strength_apply (T : StrongMonad (Type u)) {Δ X : Type u} (δ : Δ) (t : T.obj X) :
    T.str Δ X ((δ, t) : Δ × T.obj X) = fmap T.toMonad (fun x => (δ, x)) t := by
  let w : 𝟙_ (Type u) ⟶ Δ := ↾fun _ => δ
  have h₁ : T.str (𝟙_ (Type u)) X = (λ_ (T.obj X)).hom ≫ T.map (λ_ X).inv := by
    rw [← T.str_leftUnitor X, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have h₂ := T.whiskerRight_str w X
  rw [h₁, Category.assoc, ← CategoryTheory.Functor.map_comp] at h₂
  have h₃ : (λ_ X).inv ≫ w ▷ X = ↾fun x => (δ, x) := hom_ext' fun _ => rfl
  rw [h₃] at h₂
  exact congr_app h₂ ((PUnit.unit, t) : PUnit × T.obj X)

theorem proof_bind_apply (T : StrongMonad (Type u)) {Δ A B : Type u}
    (f : Δ ⟶ T.obj A) (g : Δ ⊗ A ⟶ T.obj B) (δ : Δ) :
    T.bind f g δ = mu T.toMonad B (fmap T.toMonad (fun a => g (δ, a)) (f δ)) := by
  change mu T.toMonad B (fmap T.toMonad (fun p => g p)
    (T.str Δ A ((δ, f δ) : Δ × T.obj A))) = _
  rw [proof_strength_apply, fmap_fmap]

end KleisliModel

end SSA
