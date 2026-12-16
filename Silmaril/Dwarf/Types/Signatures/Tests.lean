module

import Silmaril.Dwarf.Types.Signatures.Thms

/-! # Independent digest vectors and a declaration in a separate DWARF 5 unit -/

open Silmaril.Dwarf Silmaril.Dwarf.Types.Signatures

deriving instance DecidableEq for Except

-- RFC 1321 Appendix A.5, comparing all sixteen octets in digest order.
example : Wire.decode .big (MD5.digest []) = 0xd41d8cd98f00b204e9800998ecf8427e :=
  by decide +kernel
example : Wire.decode .big (MD5.digest [97, 98, 99]) = 0x900150983cd24fb0d6963f7d28e17f72 :=
  by decide +kernel

-- Independent Python hashlib for the octets 44 13 41 03 08 51 00 41 0b 0d 01 00.
-- The byte size precedes the name on the wire but follows it in the signature.
private def sig : Nat := 0xcc4a1a934830fe9f

private def sections (name size tag : UInt8) : Info.Sections
  | .abbrev => some ⟨#[
      1, 0x11, 1, 0, 0,
      2, tag, 0, 0x3c, 0x19, 0x03, 0x08, 0x69, 0x20, 0, 0,
      3, 0x41, 1, 0, 0,
      4, 0x13, 0, 0x0b, 0x0b, 0x03, 0x08, 0, 0, 0]⟩
  | .info => some ⟨#[
      21, 0, 0, 0, 5, 0, 1, 8, 0, 0, 0, 0,
      1, 2, name, 0, 0x9f, 0xfe, 0x30, 0x48, 0x93, 0x1a, 0x4a, 0xcc, 0,
      26, 0, 0, 0, 5, 0, 2, 8, 0, 0, 0, 0,
      0x9f, 0xfe, 0x30, 0x48, 0x93, 0x1a, 0x4a, 0xcc, 25, 0, 0, 0,
      3, 4, size, 81, 0, 0]⟩
  | _ => none

private def check (name size tag : UInt8) (r : Info.Reference) : Result Nat := do
  let s := sections name size tag
  let us ← Info.decode .standard .little s 0 .info
  let c : Context := { info := ⟨{ units := us }, fun _ => s, .little⟩ }
  return (← c.verifyLink ⟨0, .info, 0⟩ r 12).die.pos

example : check 81 1 0x13 (.unitRelative 13) = .ok 50 := by decide +kernel
example : check 81 1 0x13 (.signature sig) = .ok 50 := by decide +kernel
example : check 81 2 0x13 (.unitRelative 13) = .error (.mismatch "type signature") :=
  by decide +kernel
example : check 82 1 0x13 (.unitRelative 13) = .error (.mismatch "declaration name") :=
  by decide +kernel
example : check 81 1 0x17 (.unitRelative 13) = .error (.invalid "type declaration") :=
  by decide +kernel
