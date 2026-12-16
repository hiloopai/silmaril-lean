module

public import Silmaril.Dwarf.Wire.Defs

/-! # DWARF 5 package indexes and contribution selection -/

@[expose] public section
namespace Silmaril.Dwarf.Package
open Wire

/-- DW_SECT identifiers in a version 5 package. Identifier 2 is reserved. -/
def sectionKind : Nat → Option Section
  | 1 => some .info
  | 3 => some .abbrev
  | 4 => some .line
  | 5 => some .loclists
  | 6 => some .strOffsets
  | 7 => some .macroInfo
  | 8 => some .rnglists
  | _ => none

/-- The caller selects the CU or TU index and supplies sections of the same package. -/
structure Entry where
  signature : Nat
  start : Offset
  size : Nat
  deriving DecidableEq, Repr

structure Slot where
  signature : Nat
  row : Nat
  deriving DecidableEq, Repr

/-- A reachable successful probe. Earlier slots must be occupied by other
signatures. This relation also works with malformed tables. -/
inductive Hit (table : Array Slot) (sig step : Nat) : Nat → Nat → Nat → Prop where
  | found {i k row} : table[i]? = some ⟨sig, row⟩ → row ≠ 0 → Hit table sig step (k + 1) i row
  | skip {i k slot row} : table[i]? = some slot → slot.row ≠ 0 → slot.signature ≠ sig →
      Hit table sig step k ((i + step) % table.size) row → Hit table sig step (k + 1) i row

def probeAux (table : Array Slot) (sig step : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | k + 1, i =>
    match table[i]? with
    | none => none
    | some slot =>
      if slot.row == 0 then none
      else if slot.signature == sig then some slot.row
      else probeAux table sig step k ((i + step) % table.size)

/-- Stop on either a matching signature or an empty slot, bounded by the table size. -/
def probe (table : Array Slot) (sig : Nat) : Option Nat :=
  let m := table.size
  let step := (sig / 2 ^ 32 % m) ||| 1
  probeAux table sig step m (sig % m)

end Silmaril.Dwarf.Package
end
