module

import Silmaril.Dwarf.Wire.Writer.Thms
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

-- Check independently spelled bytes, representability boundaries and tag errors.
example : Writer.uint .big 0 0 = .ok [] := by decide +kernel
example : Writer.uint .little 0 1 = .error .overflow := by decide +kernel
example : Writer.address .big 2 258 = .ok [1, 2] := by decide +kernel
example : Writer.address .big 3 0 = .error .unsupportedWidth := by decide +kernel
example : Writer.offset .little .dwarf32 .line ⟨.line, 513⟩ = .ok [1, 2, 0, 0] := by decide +kernel
example : Writer.offset .big .dwarf64 .str ⟨.info, 0⟩ = .error .wrongSection := by decide +kernel
example : Writer.offset .big .dwarf32 .str ⟨.str, 2 ^ 32⟩ = .error .overflow := by decide +kernel
example : Writer.uleb (2 ^ 64 - 1) = .ok (List.replicate 9 255 ++ [1]) := by decide +kernel
example : Writer.uleb (2 ^ 64) = .error .overflow := by decide +kernel
example : Writer.sleb (-(2 ^ 63)) = .ok (List.replicate 9 128 ++ [127]) := by decide +kernel
example : Writer.sleb (-(2 ^ 63) - 1) = .error .overflow := by decide +kernel
example : Writer.sleb (2 ^ 63) = .error .overflow := by decide +kernel
example : Writer.zbytes [255] = .ok [255, 0] := by decide +kernel
example : Writer.zbytes [65, 0] = .error .embeddedZero := by decide +kernel
example : Writer.initialLength .little .dwarf32 0xfffffff0 = .error .overflow := by decide +kernel
example : Writer.initialLength .big .dwarf64 (2 ^ 64) = .error .overflow := by decide +kernel
example : Writer.contribution .big .dwarf64 [65] =
    .ok (List.replicate 4 255 ++ List.replicate 7 0 ++ [1, 65]) := by decide +kernel

-- Compose two writes inside an arbitrary bounded slice, without constructing a fresh cursor.
example (o : Offset) (n : Nat) (a b suffix : List UInt8) (c : Cursor)
    (ha : Writer.offset .big .dwarf32 .line o = .ok a)
    (hb : Writer.uleb n = .ok b) (hc : c.bytes = a ++ (b ++ suffix)) :
    ∃ mid rest, offset .big .dwarf32 .line c = .ok (o, mid) ∧
      uleb mid = .ok (n, rest) ∧ rest.bytes = suffix := by
  obtain ⟨mid, h, _, ht⟩ := Writer.offset_back _ _ _ _ _ ha c _ hc
  obtain ⟨rest, h', _, ht'⟩ := Writer.uleb_back _ _ hb mid _ ht
  exact ⟨mid, rest, h, h', ht'⟩

private def strict {α : Type} (p : Parser α) (bs : List UInt8) : Except Issue (α × Nat) :=
  (p.run (.ofBytes ⟨bs.toArray⟩)).map fun (v, r) => (v, r.pos)

-- The sign bit makes the very same two bytes minimal only for the signed field.
example : strict Writer.checkSleb [0xc0, 0, 9] = .ok (64, 2) := by decide +kernel
example : strict Writer.checkUleb [0xc0, 0, 9] =
    .error (.malformed "redundant LEB128 digits") := by decide +kernel
example : strict Writer.checkSleb [0xbf, 0x7f] = .ok (-65, 2) := by decide +kernel
example : strict Writer.checkSleb [0x40] = .ok (-64, 1) := by decide +kernel
example : strict Writer.checkUleb [0] = .ok (0, 1) := by decide +kernel
example : strict Writer.checkUleb [0x80, 0] =
    .error (.malformed "redundant LEB128 digits") := by decide +kernel
example : strict Writer.checkSleb [0xff, 0x7f] =
    .error (.malformed "redundant LEB128 digits") := by decide +kernel
example : run sleb [0xff, 0x7f] = .ok (-1, 2) := by decide +kernel
example : strict Writer.checkUleb [0x80] = .error (.field .truncated) := by decide +kernel
example : strict Writer.checkUleb (List.replicate 9 128 ++ [2]) =
    .error (.field .lebOverflow) := by decide +kernel
