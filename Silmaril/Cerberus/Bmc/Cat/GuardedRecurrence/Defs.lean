module

public import Silmaril.Cerberus.Bmc.Cat.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.Cat

/-- The positive left-step equations for a fixed active target, checked
only at active sources. The recursive call advances the source argument. -/
def Matrix.GuardedColumn {n : Nat} (h s : Matrix n) (active : Fin n → Bool) (b : Fin n) : Prop :=
  ∀ a, active a = true →
    (h.Holds a b ↔ s.Holds a b ∨ ∃ k, active k = true ∧ s.Holds a k ∧ h.Holds k b)

/-- No condition is imposed on the value of the solution at inactive pairs. -/
def Matrix.GuardedRecurrence {n : Nat} (h s : Matrix n) (active : Fin n → Bool) : Prop :=
  ∀ b, active b = true → h.GuardedColumn s active b

/-- Check a strict rank only on active step edges, not on raw inactive cells. -/
def Matrix.checkStrictRank {n m : Nat} (s : Matrix n)
    (active : Fin n → Bool) (rank : Fin n → Fin m) : Bool :=
  (vertices n).all fun a => (vertices n).all fun b =>
    !((s.guard active) a b) || decide (rank a < rank b)

end Silmaril.Cerberus.Bmc.Cat
