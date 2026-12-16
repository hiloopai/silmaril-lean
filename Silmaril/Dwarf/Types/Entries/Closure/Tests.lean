module

import Silmaril.Dwarf.Types.Entries.Thms

/-! Original v5 bytes with a recursive record and a separate forward declaration. -/

open Silmaril.Dwarf Silmaril.Dwarf.Types Silmaril.Dwarf.Types.Entries.Closure

private def sections (member ptr : UInt8) : Info.Sections
  | .info => some ⟨#[
      20, 0, 0, 0, 5, 0, 1, 8, 0, 0, 0, 0,
      1, 2, 8, 3, member, 0, 4, ptr, 5, 72, 0, 0]⟩
  | .abbrev => some ⟨#[
      1, 0x11, 1, 0, 0,
      2, 0x13, 1, 0x0b, 0x0b, 0, 0,
      3, 0x0d, 0, 0x49, 0x11, 0, 0,
      4, 0x0f, 0, 0x49, 0x11, 0, 0,
      5, 0x13, 0, 0x03, 0x08, 0x3c, 0x19, 0, 0, 0]⟩
  | _ => none

private def src : Info.UnitId := ⟨0, .info, 0⟩

private def probe (member ptr : UInt8) (positions : List Nat) :
    Option (Sum Issue (List Nat × List (Option Nat))) := do
  let s := sections member ptr
  let us ← (Info.decode .standard .little s 0 .info).toOption
  let info : Info.Context := ⟨{ units := us }, fun _ => s, .little⟩
  let roots ← positions.mapM fun pos => (info.catalog.resolve src (.unitRelative pos)).toOption
  match extract info roots .low with
  | .error e => return .inl e
  | .ok t => return .inr (t.targets.toList.map (·.die.pos), t.graph.types.toList.map Shape.bytes)

example : probe 18 13 [13] = some (.inr ([18, 13], [some 8, some 8])) := by decide +kernel
example : probe 18 13 [18, 13, 18] = some (.inr ([18, 13], [some 8, some 8])) := by decide +kernel
example : probe 18 13 [] = some (.inl .invalidRoots) := by decide +kernel
example : probe 13 13 [13] = some (.inl .storageCycle) := by decide +kernel
example : probe 18 19 [13] = some (.inl (.badLink ⟨src, 18, 0x0f⟩)) := by decide +kernel
example : probe 20 13 [13] = some (.inl (.incompleteStorage ⟨src, 15, 0x0d⟩)) := by decide +kernel
example : probe 18 20 [13] = some (.inr ([18, 13, 20], [some 8, some 8, none])) := by
  decide +kernel
example : probe 18 13 [20, 13] = some (.inr ([18, 13, 20], [some 8, some 8, none])) := by
  decide +kernel
example : probe 18 13 [15] = some (.inl (.unsupported ⟨src, 15, 0x0d⟩)) := by decide +kernel
