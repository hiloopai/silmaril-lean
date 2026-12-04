module

public import Silmaril.Prelude.ChoiceMonad.Defs
import Silmaril.Proofs.Prelude.ChoiceMonad.Obstructions

/-! # Checked choice-monad obstruction theorems -/

@[expose] public section

namespace Silmaril.ChoiceMonad

universe u

open Silmaril

/-- No functor on `NSet'` can agree with ordinary image on inhabited sources.
The contradiction factors `Empty → Bool` through `Unit`, whose two singleton
images are distinct. -/
theorem no_nset_prime_map
    (map : {α β : Type} → (α → β) → NSet' α → NSet' β)
    (map_comp : ∀ {α β γ : Type} (f : α → β) (g : β → γ) (s : NSet' α),
      map (g ∘ f) s = map g (map f s))
    (image_of_nonempty : ∀ {α β : Type} (_hα : Nonempty α) (f : α → β)
      (s : NSet' α), (map f s : Set β) = f '' (s : Set α)) : False :=
  Silmaril.Proofs.Prelude.ChoiceMonad.no_nset_prime_map_proof
    map map_comp image_of_nonempty

/-- A Kleisli extension is a left inverse when `k ∘ f` is `pure`. -/
theorem leftInverse_bind_pure {T : Type u → Type u}
    [Monad T] [LawfulMonad T] {α : Type u} {β : Type u}
    (f : α → β) (k : β → T α)
    (hk : ∀ a, k (f a) = pure a) :
    Function.LeftInverse (fun x : T β => x >>= k) (fun x : T α => f <$> x) :=
  Silmaril.Proofs.Prelude.ChoiceMonad.leftInverse_bind_pure_proof f k hk

end Silmaril.ChoiceMonad
