module

import Silmaril.Dwarf.Wire.Thms
import Silmaril.Wasm.Tools.Dwarf.Wire.Thms

open Silmaril.Dwarf.Wire

private def run {α : Type} (r : Reader α) (bs : List UInt8) : Except Error (α × Nat) :=
  (r (.ofBytes ⟨bs.toArray⟩)).map fun (v, rest) => (v, rest.pos)

example (e : Endian) (c rest : Cursor) (n v : Nat)
    (h : uint e n c = .ok (v, rest)) : rest.pos = c.pos + n ∧ v < 256 ^ n := by
  obtain ⟨_, hp, hv, _⟩ := (uint_iff e n c v rest).mp h
  exact ⟨hp.2.2.2.2.2, hv⟩

/-- The trailer byte must be inaccessible to the nested reader. -/
private def isolated : Bool :=
  match contribution .little (.ofBytes ⟨#[1, 0, 0, 0, 0x80, 0]⟩) with
  | .ok ((.dwarf32, s), rest) =>
    match uleb s with
    | .error .truncated => rest.pos == 5
    | _ => false
  | _ => false

deriving instance DecidableEq for Except

example : isolated = true := by decide +kernel
example : run (uint .big 2) [1, 2, 3] = .ok (258, 2) := by decide +kernel
example : run (uint .little 2) [1, 2, 3] = .ok (513, 2) := by decide +kernel
example : run (address .little 3) [0, 0, 0] = .error .unsupportedWidth := by decide +kernel
example : run (offset .big .dwarf32 .line) [0, 0, 0, 8] = .ok (⟨.line, 8⟩, 4) := by decide +kernel
example : run (initialLength .little) [0xf0, 0xff, 0xff, 0xff] = .error .reservedLength := by decide +kernel
example : run (initialLength .big) (List.replicate 4 255 ++ List.replicate 7 0 ++ [1])
  = .ok ((.dwarf64, 1), 12) := by decide +kernel
example : run uleb [0xe5, 0x8e, 0x26, 0xff] = .ok (624485, 3) := by decide +kernel
example : run sleb [0x9b, 0xf1, 0x59] = .ok (-624485, 3) := by decide +kernel
example : run uleb (List.replicate 9 255 ++ [1]) = .ok (2 ^ 64 - 1, 10) := by decide +kernel
example : run sleb (List.replicate 9 128 ++ [127]) = .ok (-(2 ^ 63), 10) := by decide +kernel
example : run uleb (List.replicate 9 128 ++ [2]) = .error .lebOverflow := by decide +kernel
example : run sleb (List.replicate 9 128 ++ [1]) = .error .lebOverflow := by decide +kernel
example : run sleb (List.replicate 10 128 ++ [0]) = .error .lebOverflow := by decide +kernel
example : (Silmaril.Wasm.Tools.Dwarf.checked uleb).run' ⟨#[0]⟩ 0 2
  = .error Silmaril.Wasm.Tools.Dwarf.errEof := by decide +kernel

example : run zbytes [0, 1] = .ok ([], 1) := by decide +kernel
example : run zbytes [255, 0, 3] = .ok ([255], 2) := by decide +kernel
example : run zbytes [65] = .error .truncated := by decide +kernel
example : Section.ofName? ".debug_unknown" = none := by decide +kernel
