module
import Silmaril.Dwarf.Bindings.Projection.Thms

namespace Silmaril.Dwarf.Bindings.Projection.Examples

open Silmaril.Dwarf
open Bindings

-- DWARF32 v5, one-byte addresses. A concrete parameter at 20 links
-- to an abstract parameter at 28. Its inline instance at 16 links to 27.
private def sections (ref : UInt8) : Info.Sections
  | .info => some ⟨#[29, 0, 0, 0, 5, 0, 1, 1, 0, 0, 0, 0,
      1, 2, 20, 10, 3, 27, 24, 4, 4, ref, 1, 1, 0x55, 0, 0, 5, 6, 120, 0, 0, 0]⟩
  | .abbrev => some ⟨#[
      1, 0x11, 1, 0, 0,
      2, 0x2e, 1, 0x11, 1, 0x12, 0x0b, 0, 0,
      3, 0x1d, 1, 0x31, 0x11, 0x11, 1, 0x12, 0x0b, 0, 0,
      4, 0x05, 0, 0x31, 0x11, 0x2c, 0x0b, 2, 0x18, 0, 0,
      5, 0x2e, 1, 0, 0,
      6, 0x05, 0, 3, 8, 0, 0, 0]⟩
  | _ => none

private def catalog (ref : UInt8) : Result Info.Catalog := do
  let us ← (Info.decode .standard .little (sections ref) 0 .info).mapError Projection.problem
  return { units := us }

private def idAt (n : Nat) : DieId := ⟨0, n⟩
private def fn : Entity := ⟨idAt 13, idAt 13⟩
private def inner : Entity := ⟨idAt 16, idAt 27⟩
private def arg : Entity := ⟨idAt 20, idAt 28⟩

private def parameter : Bindings.Binding :=
  ⟨arg, .parameter, some "x", .inlined (.subprogram fn [⟨20, 30⟩]) inner [⟨24, 28⟩], .skip 1⟩

private def project (ref : UInt8) : Result Bindings.Binding := do
  projectLocal (← catalog ref) .standard {} (idAt 20)

deriving instance DecidableEq for Except

private theorem projected : project 28 = .ok parameter := by decide +kernel
example : project 27 = .error .invalid := by decide +kernel
example : project 20 = .error .invalid := by decide +kernel
example : project 29 = .error .unavailable := by decide +kernel

private def machine (pc : Nat) : Location.Machine :=
  { size := .byte, pc, reg := fun r => if r = 5 then some 17 else none, mem := fun _ => none }

private def truth : Result (Observation Location.Expected) :=
  .ok ⟨[inner, fn], arg, .parameter, ⟨8, 17, none⟩⟩

-- The fixture supplies the expected resolved description for its known attribute.
private def fromFixture (_ : Info.Target) (a : Info.Attribute) : Result Location.Locations :=
  if a = ⟨2, 0x18, .octets [0x55]⟩ then .ok (.single (.whole (.register 5)))
  else .error .unsupported

private def run (pc : Nat) : Except CheckError Unit := do
  let cat ← (catalog 28).mapError CheckError.binding
  validateDie cat .standard {} fromFixture (idAt 20) (machine pc) none truth

example : run 25 = .ok () := by decide +kernel
example : run 24 = .error (.binding .absent) := by decide +kernel
example : run 28 = .error (.binding .absent) := by decide +kernel

end Silmaril.Dwarf.Bindings.Projection.Examples
