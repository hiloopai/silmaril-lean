module

public import Silmaril.Semantics.Elgot.Defs

/-! # Changing the loop state and transferring control at a return -/

public section
namespace Silmaril.Proofs.Semantics.Elgot

open Silmaril.Elgot

universe u v

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable {A B C D : Type u}

theorem iter_uniform (f : A → m (B ⊕ A)) (g : C → m (B ⊕ C)) (i : A → C)
    (square : ∀ a, g (i a) = f a >>= pure ∘ Sum.map id i) (a : A) :
    iter g (i a) = iter f a := by
  have comm : (f >=> liftPure (Sum.map id i)) = (liftPure i >=> g) := by
    funext x
    simp only [Bind.kleisliRight, liftPure, Function.comp_apply, pure_bind, square]
  simpa only [Bind.kleisliRight, liftPure, Function.comp_apply, pure_bind] using
    (congrFun (LawfulElgotMonad.uniformity f g i comm) a).symm

/-- Exits of a subcomputation either terminate the enclosing computation or
transfer to one of its states. The two phases can share states in the enclosing
machine. Tagging them separately lets us apply codiagonal without requiring
injectivity of the state map or uniqueness of solutions of a loop equation. -/
theorem iter_transfer (f : A → m (B ⊕ A)) (g : C → m (D ⊕ C))
    (i : A → C) (exit : B → D ⊕ C)
    (square : ∀ a, g (i a) = f a >>= pure ∘ Sum.elim exit (Sum.inr ∘ i)) (a : A) :
    iter g (i a) = iter f a >>= fun b => Sum.elim pure (iter g) (exit b) := by
  let leave : B → D ⊕ (A ⊕ C) := Sum.map id Sum.inr ∘ exit
  let layer : A ⊕ C → m ((D ⊕ (A ⊕ C)) ⊕ (A ⊕ C))
    | .inl x => f x >>= pure ∘ Sum.map leave Sum.inl
    | .inr y => g y >>= pure ∘ Sum.map Sum.inl Sum.inr
  let erase : A ⊕ C → C := Sum.elim i id
  have flat (z : A ⊕ C) : iter (iter layer) z = iter g (erase z) := by
    rw [LawfulElgotMonad.codiagonal]
    symm
    apply iter_uniform
    intro x
    cases x with
    | inl x =>
      simp only [erase, Sum.elim_inl, square, flattenBody, Bind.kleisliRight,
        layer, liftPure, bind_assoc, Function.comp_apply, pure_bind]
      apply bind_congr
      intro r
      cases r with
      | inl b => cases he : exit b <;> simp [flatten, leave, he]
      | inr _ => rfl
    | inr y =>
      simp only [erase, Sum.elim_inr, id_eq, flattenBody, Bind.kleisliRight,
        layer, liftPure, bind_assoc, Function.comp_apply, pure_bind]
      refine (bind_pure (g y)).symm.trans ?_
      apply bind_congr
      intro r
      cases r <;> rfl
  have inner : iter layer (.inl a) = iter f a >>= pure ∘ leave := by
    rw [show (iter f a >>= pure ∘ leave) = iter (mapReturn f (pure ∘ leave)) a from
      congrFun (LawfulElgotMonad.naturality f (pure ∘ leave)) a]
    apply iter_uniform
    intro x
    simp only [layer, mapReturn, bind_assoc]
    apply bind_congr
    intro r
    cases r <;> simp
  change iter g (erase (.inl a)) = _
  rw [← flat, congrFun (LawfulElgotMonad.fixpoint (iter layer)) (.inl a), inner, bind_assoc]
  apply bind_congr
  intro b
  cases he : exit b <;> simp [leave, he, flat, erase]

end Silmaril.Proofs.Semantics.Elgot
