module

import Silmaril.Dwarf.Tables.Thms

open Silmaril.Dwarf Wire Tables

/-- Get the complete table extent from the outer cursors, including the header. -/
private def exampleLayout : Bool :=
  let c := Cursor.ofBytes ⟨#[1, 0, 0, 0, 9, 1, 0, 0, 0, 8]⟩
  match contribution .little c with
  | .error _ => false
  | .ok ((f, _), mid) =>
    match contribution .little mid with
    | .error _ => false
    | .ok ((g, _), rest) =>
      contiguous c.limit [⟨c.pos, mid.pos⟩, ⟨mid.pos, rest.pos⟩] && consistent f [g]

example : exampleLayout = true := by decide +kernel
example : contiguous 0 [] = true := by decide +kernel
example : contiguous 3 [⟨0, 1⟩, ⟨2, 3⟩] = false := by decide +kernel
example : contiguous 3 [⟨0, 2⟩, ⟨1, 3⟩] = false := by decide +kernel
example : contiguous 3 [⟨0, 2⟩] = false := by decide +kernel
example : consistent .dwarf32 [.dwarf32, .dwarf64] = false := by decide +kernel

private def sections : Section → Option ByteArray
  | .info => some ⟨#[0, 0, 0, 0, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 1, 42]⟩
  | .line => some ⟨#[0, 0, 0, 0, 0]⟩
  | .addr => some ⟨#[255, 255, 255, 240]⟩
  | _ => none

private def lookup (s : Section) (t : Target) (i : Nat) (f : Format) :=
  (locate .big sections t ⟨s, i⟩ f).map Block.extent

deriving instance DecidableEq for Except

example : lookup .info .start 0 .dwarf32 = .ok ⟨0, 4⟩ := by decide +kernel
example : lookup .info .start 4 .dwarf64 = .ok ⟨4, 17⟩ := by decide +kernel
example : lookup .info .body 16 .dwarf64 = .ok ⟨4, 17⟩ := by decide +kernel
example : lookup .info .body 16 .dwarf32 = .error .formatMismatch := by decide +kernel
example : lookup .info .body 17 .dwarf64 = .error (.field .badOffset) := by decide +kernel
example : lookup .info .body 4 .dwarf32 = .error (.field .badOffset) := by decide +kernel
example : lookup .info .start 8 .dwarf64 = .error (.field .badOffset) := by decide +kernel
example : lookup .macinfo .start 0 .dwarf32 = .error .unsupportedSection := by decide +kernel
example : lookup .names .start 0 .dwarf32 = .error (.field .missingSection) := by decide +kernel
example : lookup .addr .start 0 .dwarf32 = .error (.field .reservedLength) := by decide +kernel
example : lookup .line .start 0 .dwarf32 = .error (.field .truncated) := by decide +kernel

example (e : Endian) (data : ByteArray) (bs : List Block)
    (h : scan e (.ofBytes data) = .ok bs) (i : Nat) :
    ((bs.map Block.extent).filter (·.contains i)).length = if i < data.size then 1 else 0 := by
  exact coverage _ _ ((contiguous_iff ..).mpr ((scan_iff ..).mp h).tiling) i

example : (scan .little (.ofBytes ⟨#[]⟩)).map List.length = .ok 0 := by decide +kernel
example : (scan .little (.ofBytes ⟨#[1, 0, 0, 0]⟩)).map List.length =
    .error .truncated := by decide +kernel
example (b : Block) : select [b, b] .start b.whole.pos b.format = .error .ambiguous := by
  simp [select, Target.matches]
