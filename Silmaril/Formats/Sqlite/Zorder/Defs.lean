module

public import Batteries.Data.BitVec.Lemmas

/-! Morton interleaving for a fixed bit budget, as used by SQLite's standalone
`zorder` extension. The BitVec types bound coordinates and codes by the
corresponding powers of two. SQLite's profile uses `sqlBits` and admits only
`SqlDimension`s. SQL value conversion is outside this model. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Zorder

def sqlBits : Nat := 63

abbrev SqlDimension (n : Nat) : Prop := 2 ≤ n ∧ n ≤ 24

/-- Lower-numbered axes receive the extra bits in the last partial row. -/
def axisWidth (bits : Nat) {n : Nat} (axis : Fin n) : Nat :=
  bits / n + if axis.val < bits % n then 1 else 0

/-- The position of an axis digit, counting from the least significant end. -/
def position {n : Nat} (axis : Fin n) (digit : Nat) : Nat :=
  axis.val + n * digit

abbrev Coordinates (bits n : Nat) := (axis : Fin n) → BitVec (axisWidth bits axis)

/-- Fill code position `p` from axis `p % n`, digit `p / n`. -/
def interleave {bits n : Nat} (positive : 0 < n) (x : Coordinates bits n) : BitVec bits :=
  BitVec.ofFnLE fun p => (x ⟨p.val % n, Nat.mod_lt _ positive⟩).getLsbD (p.val / n)

/-- Read the digits belonging to `axis`, in ascending position order. -/
def extract {bits n : Nat} (z : BitVec bits) (axis : Fin n) : BitVec (axisWidth bits axis) :=
  BitVec.ofFnLE fun k => z.getLsbD (position axis k.val)

end Silmaril.Formats.Sqlite.Zorder
