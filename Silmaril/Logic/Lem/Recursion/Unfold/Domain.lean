module

public import Silmaril.Logic.Lem.Recursion.Defs

/-! # Finite outputs of a deterministic producer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Unfold

variable {A B : Type} (p : A → Option (B × A))

/-- Orient the relation with the recursive call first. -/
def Follows (z x : A) : Prop := ∃ y, p x = some (y, z)

/-- A finite run must end at a stop. Merely emitting a prefix is insufficient. -/
inductive Trace : A → List B → Prop where
  | stop {x} : p x = none → Trace x []
  | emit {x y z ys} : p x = some (y, z) → Trace z ys → Trace x (y :: ys)

/-- Executable with a certificate for just the initial state. -/
def collect (x : A) (h : Acc (Follows p) x) : List B :=
  WellFounded.fixF (C := fun _ => List B) (fun s rec =>
    match e : p s with
    | none => []
    | some (y, z) => y :: rec z ⟨y, e⟩) x h

/-- Logical completion at all states. No decision procedure for accessibility is needed. -/
noncomputable def complete (outside : A → List B) (x : A) : List B :=
  letI := Classical.propDecidable
  if h : Acc (Follows p) x then collect p x h else outside x

end Silmaril.Logic.Lem.Recursion.Unfold
