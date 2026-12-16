module

import Silmaril.Dwarf.Types.Entries.Thms

/-! Kernel checks over original DWARF 5 bytes. The class has a private
nonvirtual base and a three-bit member beginning at bit nine. -/

open Silmaril.Dwarf Silmaril.Dwarf.Types Silmaril.Dwarf.Types.Entries.Layout

private structure Input where
  align : UInt8 := 2
  virtuality : UInt8 := 0
  start : UInt8 := 9
  base : UInt8 := 16

private def sections (x : Input) : Info.Sections
  | .info => some ⟨#[
      30, 0, 0, 0, 5, 0, 1, 8, 0, 0, 0, 0,
      1, 2, 7, 1, 3, 1, 4, 13, 0,
      5, 2, x.align, 6, x.base, 0, x.virtuality,
      7, 13, 3, x.start, 0, 0]⟩
  | .abbrev => some ⟨#[
      1, 0x11, 1, 0, 0,
      2, 0x24, 0, 0x3e, 0x0b, 0x0b, 0x0b, 0, 0,
      3, 0x13, 1, 0x0b, 0x0b, 0, 0,
      4, 0x0d, 0, 0x49, 0x11, 0, 0,
      5, 0x02, 1, 0x0b, 0x0b, 0x88, 1, 0x0b, 0, 0,
      6, 0x1c, 0, 0x49, 0x11, 0x38, 0x0b, 0x4c, 0x0b, 0, 0,
      7, 0x0d, 0, 0x49, 0x11, 0x0d, 0x0b, 0x6b, 0x0b, 0, 0, 0]⟩
  | _ => none

private def src : Info.UnitId := ⟨0, .info, 0⟩

private def ir : Compiler where
  shapes
    | 10 => some (.base .unsigned 1)
    | 11 => some (.record .structureType 1 [⟨none, 10, 0, 8, false⟩])
    | 12 => some (.record .classType 2 [⟨none, 11, 0, 8, false⟩, ⟨none, 10, 9, 3, true⟩])
    | _ => none
  requirements
    | 10 => some (1, [])
    | 11 => some (1, [⟨.field, .publicAccess, some 1⟩])
    | 12 => some (2, [⟨.base, .privateAccess, some 1⟩, ⟨.field, .privateAccess, none⟩])
    | _ => none

private def probe (x : Input) : Option (Sum Failure Alignment) := do
  let units ← (Info.decode .standard .little (sections x) 0 .info).toOption
  let cat : Info.Catalog := { units }
  let targets ← [13, 16, 21].mapM fun pos => (cat.resolve src (.unitRelative pos)).toOption
  let c := context ⟨cat, fun _ => sections x, .little⟩ targets.toArray .low
  match verify c src (.unitRelative 21) (10 + ·) ir 12 with
  | .error e => return .inl e
  | .ok (root, t) => return .inr (← t.nodes[root]?).alignment

example : probe {} = some (.inr (.declared 2)) := by decide +kernel
example : probe { align := 1 } = some (.inl .wrongRequirements) := by decide +kernel
example : probe { align := 0 } = some (.inl (.unsupported 2)) := by decide +kernel
example : probe { align := 3 } = some (.inl .inconsistentLayout) := by decide +kernel
example : probe { virtuality := 1 } = some (.inl (.unsupported 2)) := by decide +kernel
example : probe { base := 13 } = some (.inl (.unsupported 2)) := by decide +kernel
example : probe { start := 7 } = some (.inl .inconsistentLayout) := by decide +kernel
example : probe { start := 10 } = some (.inl (.graph .mismatch)) := by decide +kernel

example : Compatible 24 12 6 3 := by decide +kernel
example : ¬Compatible 16 4 8 4 := by decide +kernel
example : ¬Compatible 4 0 8 4 := by decide +kernel
