module

public import Silmaril.Dwarf.Wire.Defs

/-! # DWARF 5 §§7.4 and 7.34 table layout checks -/

@[expose] public section
namespace Silmaril.Dwarf.Tables
open Wire

/-- Whole table in section coordinates, including its header. -/
structure Extent where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def Extent.contains (t : Extent) (i : Nat) : Bool :=
  decide (t.start ≤ i ∧ i < t.stop)

/-- Exact tiling of a half-open interval by nonempty, ordered tables. -/
inductive Tiling : Nat → Nat → List Extent → Prop where
  | empty (i) : Tiling i i []
  | next {a b z ts} : a < b → Tiling b z ts → Tiling a z (⟨a, b⟩ :: ts)

def contiguousFrom (start stop : Nat) : List Extent → Bool
  | [] => start == stop
  | t :: ts =>
    t.start == start && decide (t.start < t.stop) && contiguousFrom t.stop stop ts

/-- Use the complete list of tables in one section. No leading, inter-table
or trailing padding is allowed by this checker. -/
def contiguous (size : Nat) (tables : List Extent) : Bool :=
  contiguousFrom 0 size tables

/-- Pass only the table formats that must agree with one unit. Different
units in the same section can have different formats. -/
def consistent (unit : Format) (referenced : List Format) : Bool :=
  referenced.all (· == unit)

end Silmaril.Dwarf.Tables
end
