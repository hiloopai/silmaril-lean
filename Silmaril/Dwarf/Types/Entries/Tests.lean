module

import Silmaril.Dwarf.Types.Entries.Thms

/-! # A DWARF 5 type unit with an anonymous five-bit field -/

open Silmaril.Dwarf Silmaril.Dwarf.Types

-- Signature 9. Root at 24, record at 25, member at 27, unsigned base at 32.
private def sections (offset : UInt8) : Info.Sections
  | .info => some ⟨#[
      32, 0, 0, 0, 5, 0, 2, 8, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 25, 0, 0, 0,
      1, 2, 1, 3, 32, 5, offset, 0, 4, 7, 1, 0]⟩
  | .abbrev => some ⟨#[
      1, 0x41, 1, 0, 0,
      2, 0x13, 1, 0x0b, 0x0b, 0, 0,
      3, 0x0d, 0, 0x49, 0x11, 0x0d, 0x0b, 0x6b, 0x0b, 0, 0,
      4, 0x24, 0, 0x3e, 0x0b, 0x0b, 0x0b, 0, 0, 0]⟩
  | _ => none

private def src : Info.UnitId := ⟨0, .info, 0⟩

private def context (offset : UInt8) : Option Entries.Context := do
  let us ← (Info.decode .standard .little (sections offset) 0 .info).toOption
  let cat : Info.Catalog := { units := us }
  let t ← (cat.resolve src (.signature 9)).toOption
  let b ← (cat.resolve src (.unitRelative 32)).toOption
  return ⟨cat, #[b, t], fun _ _ => none, .low, .standard⟩

private def graph : Graph := { types := #[
  .base .unsigned 1, .record .structureType 1 [⟨none, 0, 3, 5, true⟩]] }

private def m : Location.Machine := {
  size := .double, pc := 0, reg := fun _ => none, mem := fun _ => some 141 }

private def probe (offset : UInt8) (address : Nat) : Option Bool := do
  let c ← context offset
  let q : Entries.FieldQuery := ⟨[.field 0], .frame 0, 96, 0, 17⟩
  (c.verifyField src (.signature 9) graph id graph.lookup 1 q m (some address)).toOption

example : probe 3 96 = some true := by decide +kernel
example : probe 3 97 = some false := by decide +kernel
example : probe 2 96 = none := by decide +kernel
example : probe 4 96 = none := by decide +kernel
