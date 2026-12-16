module

public import Silmaril.Logic.Hoare.Implementation.Refinement
public import Silmaril.Logic.Hoare.Transport.Separation

/-! # Extending a state by a saved component and transporting resource splits -/

@[expose] public section

namespace Silmaril.Logic.Hoare.Implementation

open Fragment Silmaril.Logic.Hoare.Function

universe u

/-- The extra state can only be omitted when decoding an exit if it
matches the original entry. -/
def saved (A B F : Type*) : Representation A B (A × F) (B × F) :=
  projected Prod.fst (fun x y b => y = (b, x.2))

theorem saved_frame {A B F : Type*} (f : A → B → Prop) :
    PreservesFrame (saved A B F) f (fun x y => f x.1 y.1 ∧ y.2 = x.2) := by
  rintro _ _ _ _ rfl rfl hf
  exact ⟨hf, rfl⟩

/-- Carry the frame around a computation, including failed and
nonterminating branches. -/
def carry {A : Type*} {B F : Type u} (s : A → Behavior B) (x : A × F) : Behavior (B × F) :=
  (s x.1).bind (fun b => .done (b, x.2))

end Silmaril.Logic.Hoare.Implementation
