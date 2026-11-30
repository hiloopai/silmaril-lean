module

public import Silmaril.Computability.BusyBeaver.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

public section

namespace Silmaril.Computability.BusyBeaver

variable {Q Γ : Type}

instance [Fintype Q] [Fintype Γ] : Fintype (Instruction Q Γ) :=
  Fintype.ofEquiv (Γ × Bool × Q)
    { toFun := fun (write, right, target) => ⟨write, if right then .right else .left, target⟩
      invFun := fun i => (i.write, i.move == .right, i.target)
      left_inv := by rintro ⟨_, right, _⟩; cases right <;> rfl
      right_inv := by rintro ⟨_, move, _⟩; cases move <;> rfl }

/-- Every assignment to the state-symbol table occurs in this finite type. -/
instance [Fintype Q] [Fintype Γ] [DecidableEq Q] [DecidableEq Γ] : Fintype (Machine Q Γ) :=
  Fintype.ofEquiv (Q → Γ → Option (Instruction Q Γ))
    { toFun := Machine.mk
      invFun := Machine.transition
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The set of exact first-halt times realized on a blank tape. -/
@[expose] def haltTimes [Inhabited Q] [Inhabited Γ] : Set Nat :=
  {n | ∃ m : Machine Q Γ, n ∈ m.haltTime}

/-- The exact first-halt time, with zero assigned to a nonhalting machine. -/
@[expose] noncomputable def Machine.haltTimeOrZero [Inhabited Q] [Inhabited Γ] (m : Machine Q Γ) : Nat :=
  open Classical in m.haltTime.getOrElse 0

/-- The maximum exact first-halt time among all tables of the given dimensions.
A zero dimension has value zero by convention. For positive dimensions the maximum
uses the blank-symbol and initial-state index zero, and assigns zero to divergent runs. -/
@[expose] noncomputable def timeMaximum : Nat → Nat → Nat
  | states + 1, symbols + 1 =>
    Finset.univ.sup (Machine.haltTimeOrZero (Q := Fin (states + 1)) (Γ := Fin (symbols + 1)))
  | _, _ => 0

/-- The two-symbol Busy Beaver time function, counting the final undefined attempt. -/
@[expose] noncomputable def BB (states : Nat) : Nat := timeMaximum states 2

end Silmaril.Computability.BusyBeaver
