module

import Silmaril.Dwarf.Package.Thms

/-! Original version 5 bytes. Signature zero is occupied at slot zero. -/

open Silmaril.Dwarf Silmaril.Dwarf.Package

private def little (column : UInt8 := 3) (size : UInt8 := 6) : ByteArray := ⟨#[
  5, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, column, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, size, 0, 0, 0]⟩

private def big : ByteArray := ⟨#[
  0, 5, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 2,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 6]⟩

private def sections (id : UInt8) : Sections
  | .info => some ⟨#[17, 0, 0, 0, 5, 0, 5, 8, 0, 0, 0, 0, id, 0, 0, 0, 0, 0, 0, 0, 1]⟩
  | .abbrev => some ⟨#[1, 0x11, 0, 0, 0, 0]⟩
  | _ => none

private def src (id : UInt8) : Input := ⟨7, .little, sections id, little, none⟩

example : (Index.decode .cu .big big).toOption = (Index.decode .cu .little little).toOption := by
  decide +kernel
example : (Index.decode .cu .little (little 4)).isOk = false := by decide +kernel
example : (Index.decode .cu .little (little 3 0)).isOk = false := by decide +kernel
example : (Package.read (src 0)).isOk = true := by decide +kernel
example : (Package.read (src 1)).isOk = false := by decide +kernel
example : (directory { src 0 with tuIndex := some little }).isOk = false := by decide +kernel

private def table : Index := {
  slots := #[⟨4, 1⟩, ⟨8, 2⟩, ⟨0, 0⟩, ⟨0, 0⟩], rows := #[4, 8] }

example : table.Hash := by decide +kernel
example : ¬({ table with slots := #[⟨4, 1⟩, ⟨0, 0⟩, ⟨8, 2⟩, ⟨0, 0⟩] }).Hash := by
  decide +kernel
example : ¬({ table with slots := #[⟨4, 1⟩, ⟨8, 2⟩, ⟨8, 2⟩, ⟨0, 0⟩] }).Hash := by
  decide +kernel
example : (List.range 8).map (bucket 8 (2 * 2^32 + 6)) = [6, 1, 4, 7, 2, 5, 0, 3] := by
  decide +kernel

private def cell (off : Nat) : Entry := ⟨99, ⟨.abbrev, off⟩, 4⟩
private def dir : Directory := ⟨{ entries := [cell 12] }, {}⟩

example : (cell 0).Compatible (cell 0) := by decide +kernel
example : ¬(cell 0).Compatible (cell 3) := by decide +kernel
example : Tiles [cell 4, cell 0] 8 := by decide +kernel
example : ¬Tiles [cell 0, cell 5] 9 := by decide +kernel
example : dir.translate? ⟨.cu, 99⟩ ⟨.abbrev, 2⟩ 2 = some ⟨.abbrev, 14⟩ := by decide +kernel
example : dir.translate? ⟨.cu, 99⟩ ⟨.abbrev, 2⟩ 3 = none := by decide +kernel
example : dir.translate? ⟨.tu, 99⟩ ⟨.abbrev, 2⟩ 1 = none := by decide +kernel

private def cuOnly : Index := {
  rows := #[99], columns := #[.info, .abbrev, .loclists]
  entries := [⟨99, ⟨.info, 0⟩, 21⟩, cell 0] }

example : cuOnly.Matrix .cu := by decide +kernel
example : ¬cuOnly.Matrix .tu := by decide +kernel
example : 0x73 ∈ inherited ∧ 0x72 ∉ inherited ∧ 0x74 ∉ inherited := by decide +kernel
