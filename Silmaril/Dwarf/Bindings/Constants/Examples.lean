module

import Silmaril.Dwarf.Bindings.Constants.Thms

namespace Silmaril.Dwarf.Bindings.Constants.Examples

deriving instance DecidableEq for Except

open Constant

-- Interpret the same one-byte form as a signed integer or an unsigned integer.
private def fixed : Info.Attribute := ⟨0x1c, 0x0b, .unsigned 255⟩
example : encode ⟨2, .signed⟩ fixed = .ok [255, 255] := by decide +kernel
example : encode ⟨2, .unsigned⟩ fixed = .ok [255, 0] := by decide +kernel
example : encode ⟨2, .raw⟩ fixed = .error .conflict := by decide +kernel
example : encode ⟨1, .unsigned⟩ ⟨0x1c, 0x0f, .unsigned 256⟩ = .error .conflict :=
  by decide +kernel
example : encode ⟨1, .signed⟩ ⟨0x1c, 0x21, .signed (-128)⟩ = .ok [128] :=
  by decide +kernel
example : encode ⟨2, .raw⟩ ⟨0x1c, 0x09, .octets [1]⟩ = .error .incomplete :=
  by decide +kernel
example : encode ⟨1, .raw⟩ ⟨0x1c, 8, .octets [1]⟩ = .error .unsupported :=
  by decide +kernel

-- DWARF 4 parameter in [40, 50), with signed LEB128 constant -2.
private def sections : Info.Sections
  | .info => some ⟨#[15, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1,
      1, 2, 40, 10, 3, 0x7e, 0, 0]⟩
  | .abbrev => some ⟨#[
      1, 0x11, 1, 0, 0,
      2, 0x2e, 1, 0x11, 1, 0x12, 0x0b, 0, 0,
      3, 0x05, 0, 0x1c, 0x0d, 0, 0, 0]⟩
  | _ => none

private def entity (pos : Nat) : Entity := ⟨⟨0, pos⟩, ⟨0, pos⟩⟩

private def check (pc actual value : Nat) : Except CheckError Unit := do
  let us ← (Info.decode .standard .little sections 0 .info).mapError
    (fun e => CheckError.binding (Projection.problem e))
  let m : Location.Machine :=
    { size := .byte, pc := actual, reg := fun _ => none, mem := fun _ => none }
  validateConstant { units := us } .standard {} (entity 15).die pc ⟨2, .signed⟩ m
    (.ok ⟨[entity 12], entity 15, .parameter, ⟨16, value, none⟩⟩)

example : check 41 41 65534 = .ok () := by decide +kernel
example : check 41 42 65534 = .error (.binding .mismatch) := by decide +kernel
example : check 50 50 65534 = .error (.binding .absent) := by decide +kernel
example : check 41 41 254 = .error (.binding .mismatch) := by decide +kernel

private def competing : Result Unit := do
  let us ← (Info.decode .standard .little sections 0 .info).mapError Projection.problem
  let some u := us.head? | throw .invalid
  let body : List Info.Event := u.body.map fun ev => match ev with
    | .entry d => if d.pos = 15 then
        .entry { d with attrs := ⟨2, 0x18, .octets [0x50]⟩ :: d.attrs } else ev
    | _ => ev
  let _ ← concreteStorage { units := [{ u with body }] } (storage ⟨2, .signed⟩) (entity 15).die
  return ()

example : competing = .error .conflict := by decide +kernel

end Silmaril.Dwarf.Bindings.Constants.Examples
