module
import Silmaril.Dwarf.Bindings.Local.Thms

open Silmaril.Dwarf
open Bindings

namespace Silmaril.Dwarf.Bindings.Local.Examples

private def idAt (n : Nat) : DieId := ⟨0, n⟩
private def fn : Entity := ⟨idAt 13, idAt 13⟩
private def inner : Entity := ⟨idAt 16, idAt 27⟩
private def arg : Entity := ⟨idAt 20, idAt 28⟩

private def parameter : Bindings.Binding :=
  ⟨arg, .parameter, some "x", .inlined (.subprogram fn [⟨20, 30⟩]) inner [⟨24, 28⟩], .skip 1⟩

deriving instance DecidableEq for Except

private def machine (pc : Nat) : Location.Machine :=
  { size := .byte, pc, reg := fun r => if r = 5 then some 17 else none, mem := fun _ => none }

private def truth : Result (Observation Location.Expected) :=
  .ok ⟨[inner, fn], arg, .parameter, ⟨8, 17, none⟩⟩

private def testCopies (ls : Location.Locations) : Except CheckError Unit :=
  validateLocal (.ok [parameter]) (.name "x") (fun _ => .ok ls) (machine 27) none truth

private def copies (other : Location.Simple) : Location.Locations :=
  { entries := [⟨⟨25, 28⟩, .whole (.register 5)⟩, ⟨⟨27, 28⟩, .whole other⟩] }

example : testCopies (copies (.implicit [17])) = .ok () := by decide +kernel
example : testCopies (copies (.implicit [18])) = .error (.binding .mismatch) := by decide +kernel
example : testCopies (copies (.register 6)) = .error (.machine (.missingRegister 6)) :=
  by decide +kernel
example : testCopies {} = .error (.binding .unavailable) := by decide +kernel
example : testCopies (.single (.composite [⟨.register 5, 4, 0⟩, ⟨.absent, 4, 0⟩])) =
    .error (.binding .incomplete) := by decide +kernel

end Silmaril.Dwarf.Bindings.Local.Examples
