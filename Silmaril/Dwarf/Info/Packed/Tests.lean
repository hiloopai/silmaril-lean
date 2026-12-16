module

import Silmaril.Dwarf.Info.Packed.Thms
import Silmaril.Dwarf.Info.Packed.BlockTests
import Silmaril.Dwarf.Info.Packed.DenseTests

/-! # Packed-page boundaries and failed checks by kernel reduction -/

open Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Packed

private def crossing := View.pages 34 fun i =>
  if i = 0 then 0x81 <<< 248 else 0x8001

example : crossing.uleb 34 31 = some (129, 33) := by decide +kernel
example : crossing.uleb 32 31 = none := by decide +kernel
example : crossing.uleb 34 33 = none := by decide +kernel
example : crossing.lengthField 34 31 (some 2) = some (385, 33) := by decide +kernel
example : crossing.skip 34 31 (.block (some 2)) = none := by decide +kernel
example : crossing.skip 34 31 .string = none := by decide +kernel

private def three := View.pages 3 fun _ => 0x800007
private def data : ByteArray := ⟨#[7, 0, 0x80]⟩

example : three.Agrees data := checked_image (by decide +kernel)
  (check_join (n := 1) (k := 2) (by decide +kernel) (by decide +kernel))
example : three.check ⟨#[7, 0, 1]⟩ 0 3 = false := by decide +kernel
example : three.check data 1 3 = false := by decide +kernel

private def input (bs : List UInt8) := View.ofBytes ⟨bs.toArray⟩
private def owner : UnitId := ⟨4, .info, 0⟩
private def hdr : Header := ⟨owner, .v5, .dwarf32, 8, 0, .compile, 15⟩

-- Invalid version, unit type, short section, reserved initial length.
example : (input [9, 0, 0, 0, 6, 0, 1, 8, 0, 0, 0, 0, 1]).header owner = none := by decide +kernel
example : (input [9, 0, 0, 0, 5, 0, 9, 8, 0, 0, 0, 0, 1]).header owner = none := by decide +kernel
example : (input [9, 0, 0, 0, 5, 0, 1, 8]).header owner = none := by decide +kernel
example : (input [0xf0, 0xff, 0xff, 0xff]).header owner = none := by decide +kernel

private def split := input [17, 0, 0, 0, 5, 0, 5, 8, 0, 0, 0, 0, 42, 0, 0, 0, 0, 0, 0, 0, 1]
example : (split.header ⟨1, .dwo, 0⟩).map Header.kind = some (.splitCompile 42) := by decide +kernel
example : split.header owner = none := by decide +kernel

private def attr (bs : List UInt8) (form : Nat) :=
  (input bs).attribute { hdr with stop := bs.length } 0 ⟨0x1c, form, none⟩

example : attr [0x16, 0x21, 0x7f] 0x16 = some 3 := by decide +kernel
example : attr [0x21, 0x80] 0x16 = none := by decide +kernel
example : attr [0x77, 0] 0x16 = none := by decide +kernel
example : attr [97, 98, 0, 99] 8 = some 3 := by decide +kernel
example : attr [0x80, 0, 7] 0x18 = some 2 := by decide +kernel
example : attr (List.replicate 9 0xff ++ [2]) 0x0f = none := by decide +kernel
example : fixed hdr ⟨0x1c, 0x04, none⟩ = none := by decide +kernel
example : fixed hdr ⟨0x1c, 0x21, some (-1)⟩ = some 0 := by decide +kernel

-- A child with a GNU attribute and a following undeclared code.
private def query (off : UInt8) (count goal : Nat) : Option Framing.Result := do
  let info := input [12, 0, 0, 0, 5, 0, 1, 8, off, 0, 0, 0, 1, 2, 4, 99]
  let abbr := input [1, 0x11, 1, 0, 0, 2, 0x1d, 0, 0xb8, 0x42, 0x0b, 0, 0, 0]
  let m ← (start .standard info abbr 4 .info).toOption
  (m.probe Framing.initial count goal).map Prod.fst

example : query 0 2 13 = some .pending := by decide +kernel
example : query 0 6 13 = some (.answer (some ⟨owner, ⟨13, 15⟩, some 2⟩)) := by decide +kernel
example : query 0 6 14 = some (.answer none) := by decide +kernel
example : query 0 6 15 = none := by decide +kernel
example : query 5 6 13 = none := by decide +kernel

private def codes := View.pages 7 fun _ => 0x02080307020602

-- A single mismatched interior code invalidates a proposed longer run.
example : Codes codes 0 2 2 2 :=
  codes_join (n := 1) (k := 1) (checkCodes_iff.mp (by decide +kernel))
    (checkCodes_iff.mp (by decide +kernel))
example : checkCodes codes 0 2 4 2 = false := by decide +kernel

private def tu := input [22, 0, 0, 0, 4, 0, 0, 0, 0, 0, 8, 7, 0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 1, 2, 0]
example : (tu.header ⟨0, .types, 0⟩).map Header.kind = some (.typeUnit 7 24) := by decide +kernel
