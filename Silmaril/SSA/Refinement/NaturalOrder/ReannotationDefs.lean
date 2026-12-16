module

public import Silmaril.SSA.Refinement.NaturalOrder.CounterDefs

/-! Neel Krishnaswami, *ssa-v2*, concurrent invariant safety §§1.3, 2(f).
Replacements of the five formulas in N8. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section

namespace SSA.Refinement.NaturalOrder.N8

open Pool
variable {A : Type} [DecidableEq A] [Infinite A]

/-- The entry and stop formulas of a fork. -/
abbrev Contract (A : Type) := Std.Fml A × Std.Fml A

/-- Change both forks' annotations without moving or inserting any action.
The second contract can depend on the first fresh handle. -/
def workers (l a : A) (F : Contract A) (G : A → Contract A) : Code A :=
  Tree.node ⟨.inr .fork, F⟩ (Sum.elim (fun i =>
    Tree.node ⟨.inr .fork, G i⟩ (Sum.elim (fun j => joinN i (joinN j (finish l a)))
      (fun _ => increment l a))) (fun _ => increment l a))

/-- Every formula position of N8 is a parameter. The lock name is
available at both forks. The heap actions and join order are unchanged. -/
def annotated (l : A) (R : Std.Fml A) (F : A → Contract A) (G : A → A → Contract A) : Code A :=
  Tree.node ⟨.inr .newlock, R⟩ fun a => workers l a (F a) (G a)

end SSA.Refinement.NaturalOrder.N8
