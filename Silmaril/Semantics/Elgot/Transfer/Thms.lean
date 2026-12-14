module

public import Silmaril.Semantics.Elgot.Thms
import Silmaril.Proofs.Semantics.Elgot.Transfer

/-! # Changing the state and transferring control in complete Elgot iteration -/

public section

namespace Silmaril.Elgot

universe u v

variable {m : Type u → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable {A B C D : Type u}

/-- If a state map preserves each step and its returned value, it preserves
the result of iteration. -/
theorem iter_uniform (f : A → m (B ⊕ A)) (g : C → m (B ⊕ C)) (i : A → C)
    (square : ∀ a, g (i a) = f a >>= pure ∘ Sum.map id i) (a : A) :
    iter g (i a) = iter f a :=
  Proofs.Semantics.Elgot.iter_uniform f g i square a

/-- If each step of `g` from `i a` simulates `f` with exits redirected by
`exit`, run `f` first. Each exit either returns a value or resumes `g`.
The state map need not be injective. -/
theorem iter_transfer (f : A → m (B ⊕ A)) (g : C → m (D ⊕ C))
    (i : A → C) (exit : B → D ⊕ C)
    (square : ∀ a, g (i a) = f a >>= pure ∘ Sum.elim exit (Sum.inr ∘ i)) (a : A) :
    iter g (i a) = iter f a >>= fun b => Sum.elim pure (iter g) (exit b) :=
  Proofs.Semantics.Elgot.iter_transfer f g i exit square a

end Silmaril.Elgot
