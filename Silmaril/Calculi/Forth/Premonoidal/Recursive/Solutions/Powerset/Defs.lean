module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.Kleisli

/-! # Pointwise order on stateful powerset interpretations -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Powerset
open Typed Concrete
open scoped Elgot.Nondet

variable {A P T W N : Type} {S : Spec A P T} {sig : Signatures N T} {i o : Shape T}

abbrev layout (S : Spec A P T) (W : Type) := (stackLayout S).lift (J (StateT W SetM))

/-- Inclusion of possible results, retaining both the stack and the world. -/
def Below (f g : (layout S W).Arrow i o) : Prop :=
  ∀ (x : Stack S i) w y, y ∈ₘ (f.of x : StateT W SetM (Stack S o)).run w →
    y ∈ₘ (g.of x : StateT W SetM (Stack S o)).run w

def Included (ρ τ : Model.Names (layout S W) sig) : Prop :=
  ∀ n e ok, Below (ρ n e ok) (τ n e ok)

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Powerset
