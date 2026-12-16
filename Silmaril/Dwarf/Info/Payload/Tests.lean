module

import Silmaril.Dwarf.Info.Payload.Thms

/-! # Independent form vectors checked by kernel reduction -/

open Silmaril.Dwarf Silmaril.Dwarf.Info

private def header : Header := ⟨⟨0, .info, 0⟩, .v5, .dwarf32, 8, 0, .compile, 100⟩

/-- Check one payload followed by an untouched sentinel. The name is
immaterial here. Attribute class compatibility is a separate tree check. -/
private def reads (form : Nat) (bytes : List UInt8) (value : Value)
    (actual : Nat := form) (ic : Option Int := none)
    (h : Header := header) (e : Wire.Endian := .little) : Bool :=
  let c := Wire.Cursor.ofBytes ⟨(bytes ++ [0xee]).toArray⟩
  match Read.readAttribute e h ⟨0x13, form, ic⟩ c with
  | .ok (a, rest) =>
    a == ⟨0x13, actual, value⟩ && rest.pos == bytes.length && rest.bytes == [0xee]
  | .error _ => false

private def fixed (forms : List Nat) (width : Nat) : Bool :=
  forms.all fun f => reads f (List.replicate width 0xff) (.unsigned (256 ^ width - 1))

example : fixed [0x0b, 0x0c, 0x11, 0x25, 0x29] 1 := by decide +kernel
example : fixed [0x05, 0x12, 0x26, 0x2a] 2 := by decide +kernel
example : fixed [0x27, 0x2b] 3 := by decide +kernel
example : fixed [0x06, 0x0e, 0x10, 0x13, 0x17, 0x1c, 0x1d, 0x1f, 0x28, 0x2c] 4 := by decide +kernel
example : fixed [0x01, 0x07, 0x14, 0x20, 0x24] 8 := by decide +kernel
example : fixed [0x1e] 16 := by decide +kernel
example : reads 0x27 [1, 2, 3] (.unsigned 0x010203) (e := .big) := by decide +kernel
example : reads 0x10 [1, 2, 3, 4, 5, 6, 7, 8] (.unsigned 0x0807060504030201)
    (h := { header with version := .v4, format := .dwarf64, addressSize := 4 }) := by decide +kernel

example : reads 0x03 [2, 0, 0, 7] (.octets [0, 7]) := by decide +kernel
example : reads 0x04 [0, 0, 0, 1, 0] (.octets [0]) (e := .big) := by decide +kernel
example : reads 0x08 [65, 0] (.octets [65]) := by decide +kernel
example : reads 0x09 [0x81, 0, 0] (.octets [0]) := by decide +kernel
example : reads 0x0a [0] (.octets []) := by decide +kernel
example : reads 0x18 [1, 0x9c] (.octets [0x9c]) := by decide +kernel
example : reads 0x0d [0xff, 0x7e] (.signed (-129)) := by decide +kernel
example : [0x0f, 0x15, 0x1a, 0x1b, 0x22, 0x23].all
    (fun f => reads f [0x81, 1] (.unsigned 129)) := by decide +kernel
example : reads 0x19 [] (.unsigned 1) := by decide +kernel
example : reads 0x21 [] (.signed (-3)) (ic := some (-3)) := by decide +kernel
example : reads 0x16 [0x96, 0, 0x16, 0x21, 0xff, 0x7f] (.signed (-1)) 0x21 := by decide +kernel
example : reads 0x16 [0x19] (.unsigned 1) 0x19 := by decide +kernel

/-- Trailer bytes lie outside the bounded reader. They cannot complete
an unterminated selector, string, block, integer or implicit constant. -/
private def fails (f : Nat) (bs : List UInt8) (ic : Option Int := none)
    (v : Version := .v5) : Bool :=
  let input := Wire.Cursor.ofBytes ⟨(bs ++ [0, 0, 0, 0]).toArray⟩
  match Wire.take bs.length input with
  | .error _ => false
  | .ok (slice, _) =>
    !(Read.readAttribute .little { header with version := v } ⟨0x13, f, ic⟩ slice).isOk

example : fails 0x16 [0x16, 0x80] := by decide +kernel
example : fails 0x16 [0x21] := by decide +kernel
example : fails 0x16 [0x21, 0] (some 9) := by decide +kernel
example : fails 0x16 [0x21, 0] (v := .v4) := by decide +kernel
example : fails 0x16 [2] := by decide +kernel
example : fails 0x21 [1] := by decide +kernel
example : fails 0x08 [1] := by decide +kernel
example : fails 0x09 [2, 0] := by decide +kernel
example : fails 0x06 [1, 2, 3] := by decide +kernel

private def declarations : Bool :=
  let c := Wire.Cursor.ofBytes ⟨#[0x13, 0x21, 0x7d, 0x0b, 0x16, 0, 0, 0xee]⟩
  match Read.specs .standard .v5 c with
  | .ok (ss, rest) => ss == [⟨0x13, 0x21, some (-3)⟩, ⟨0x0b, 0x16, none⟩] && rest.pos == 7
  | .error _ => false

example : declarations := by decide +kernel
example : (Read.specs .standard .v5 (.ofBytes ⟨#[0x13, 0x21, 0x80]⟩)).isOk = false :=
  by decide +kernel

example (p : Profile) (sections : Sections) (e : Wire.Endian) (us : List DebugUnit)
    (ok : decode p e sections 0 .info = .ok us) (u : DebugUnit) (mem : u ∈ us) :
    ∃ bs, sections .info = some bs ∧ Payload.UnitBytes sections e bs u := by
  obtain ⟨bs, present, exactBytes⟩ := Payload.decode_payloads ok
  exact ⟨bs, present, exactBytes u mem⟩
