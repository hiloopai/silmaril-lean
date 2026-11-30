module

@[expose] public section

namespace Silmaril.Semantics.Cellular.RadiusOne

universe u

/-- A row indexed by the integers. -/
abbrev Config (α : Type u) := Int → α

/-- A radius-one rule reads the left, center and right cells, in that order. -/
abbrev LocalRule (α : Type u) := α → α → α → α

variable {α : Type u}

/-- Update all cells synchronously from the same input row. -/
def step (rule : LocalRule α) (row : Config α) : Config α :=
  fun i => rule (row (i - 1)) (row i) (row (i + 1))

/-- The row after the given number of synchronous updates. -/
def evolve (rule : LocalRule α) : Nat → Config α → Config α
  | 0, row => row
  | n + 1, row => evolve rule n (step rule row)

end Silmaril.Semantics.Cellular.RadiusOne
