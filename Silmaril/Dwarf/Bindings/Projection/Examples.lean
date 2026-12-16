module
import Silmaril.Dwarf.Bindings.Sections.Thms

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
  ⟨arg, .parameter, some "x",
    .inlined (.subprogram fn [⟨20, 30⟩]) inner [⟨24, 28⟩], .skip 1⟩

private def project (ref : UInt8) : Result Bindings.Binding := do
  projectLocal (← catalog ref) .standard {} (idAt 20)

deriving instance DecidableEq for Except

private theorem projected : project 28 = .ok parameter := by decide +kernel
example : project 27 = .error .invalid := by decide +kernel
example : project 20 = .error .invalid := by decide +kernel
example : project 29 = .error .unavailable := by decide +kernel

-- The high-PC form distinguishes an absolute address from a displacement.
private def bounds (form hi : Nat) : Result Ranges := do
  let t ← Projection.target (← catalog 28) fn.die
  let attrs : List Info.Attribute := [⟨0x11, 1, .unsigned 250⟩, ⟨0x12, form, .unsigned hi⟩]
  Projection.code {} { t with die := { t.die with attrs } }

example : bounds 0x0b 6 = .ok [⟨250, 256⟩] := by decide +kernel
example : bounds 0x0b 7 = .error .invalid := by decide +kernel
example : bounds 1 7 = .error .invalid := by decide +kernel
example : bounds 1 250 = .ok [⟨250, 250⟩] := by decide +kernel

private def duplicate : Result Binding := do
  let cat ← catalog 28
  projectLocal { cat with units := cat.units ++ cat.units } .standard {} arg.die

example : duplicate = .error .ambiguous := by decide +kernel

private def machine (pc : Nat) : Location.Machine :=
  { size := .byte, pc, reg := fun r => if r = 5 then some 17 else none, mem := fun _ => none }

private def truth : Result (Observation Location.Expected) :=
  .ok ⟨[inner, fn], arg, .parameter, ⟨8, 17, none⟩⟩

private def run (pc : Nat) : Except CheckError Unit := do
  let cat ← (catalog 28).mapError CheckError.binding
  let src := SectionInputs.ofSections cat (fun _ => sections 28)
  validateDie cat .standard src.tables src.storage (idAt 20) (machine pc) none truth

example : run 25 = .ok () := by decide +kernel
example : run 24 = .error (.binding .absent) := by decide +kernel
example : run 28 = .error (.binding .absent) := by decide +kernel

-- A v5 return-only call at 16 and an instruction-only tail call at 19.
private def callSections (origin : UInt8) : Info.Sections
  | .info => some ⟨#[21, 0, 0, 0, 5, 0, 1, 1, 0, 0, 0, 0,
      1, 2, 40, 10, 3, 50, origin, 4, 48, 13, 0, 5, 0]⟩
  | .abbrev => some ⟨#[
      1, 0x11, 1, 0, 0,
      2, 0x2e, 1, 0x11, 1, 0x12, 0x0b, 0, 0,
      3, 0x48, 0, 0x7d, 1, 0x7f, 0x11, 0x58, 0x21, 0, 0x59, 0x21, 7, 0, 0,
      4, 0x48, 0, 0x81, 1, 1, 0x82, 1, 0x19, 0x7f, 0x11, 0, 0,
      5, 0x2e, 0, 0, 0, 0]⟩
  | _ => none

private def calls (origin : UInt8) : Result (List CallSite) := do
  let units ← (Info.decode .standard .little (callSections origin) 0 .info).mapError problem
  projectCalls { units } .standard {} [idAt 16, idAt 19]

example : validateCall (calls 23) (.returnAddress 50)
    (.ok ⟨idAt 16, [fn], idAt 23, false⟩) = .ok () := by decide +kernel
example : validateCall (calls 23) (.instruction 48)
    (.ok ⟨idAt 19, [fn], fn.die, true⟩) = .ok () := by decide +kernel
example : lookupCall (calls 23) (.returnAddress 48) = .error .absent := by decide +kernel
example : calls 16 = .error .invalid := by decide +kernel
example : calls 17 = .error .unavailable := by decide +kernel
example : validateCall (calls 13) (.returnAddress 50)
    (.ok ⟨idAt 16, [fn], idAt 23, false⟩) = .error .mismatch := by decide +kernel

private def callPoint (policy : FilePolicy) (withColumn : Bool) : Result Unit := do
  let units ← (Info.decode .standard .little (callSections 23) 0 .info).mapError problem
  let files := fun (u : Info.UnitId) (n : Nat) =>
    if u.objectId = 0 ∧ u.start = 0 ∧ n = 0 then .ok "probe.c" else .error .unavailable
  validatePoint { units } .standard (.call (idAt 16)) policy files withColumn
    (.ok ⟨.call (idAt 16), "probe.c", 7, none⟩)

example : callPoint .dwarf5Primary false = .ok () := by decide +kernel
example : callPoint .section214 false = .error .incomplete := by decide +kernel
example : callPoint .dwarf5Primary true = .error .incomplete := by decide +kernel

-- V4. A local refers to an abstract variable that in turn supplies a
-- specification. The intermediate name overrides the terminal declaration.
private def inherited (spec : UInt8) : Result Binding := do
  let input : Info.Sections
    | .info => some ⟨#[22, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1,
        1, 2, 40, 10, 3, 18, 0, 4, spec, 120, 0, 5, 121, 0, 0]⟩
    | .abbrev => some ⟨#[1, 0x11, 1, 0, 0,
        2, 0x2e, 1, 0x11, 1, 0x12, 0x0b, 0, 0,
        3, 0x34, 0, 0x31, 0x11, 0, 0,
        4, 0x34, 0, 0x47, 0x11, 3, 8, 0, 0,
        5, 0x34, 0, 3, 8, 0x3c, 0x19, 0, 0, 0]⟩
    | _ => none
  let units ← (Info.decode .standard .little input 0 .info).mapError problem
  projectLocal { units } .standard {} (idAt 15)

private theorem nearestName : inherited 22 =
    .ok ⟨⟨idAt 15, idAt 22⟩, .variable, some "x",
         .subprogram ⟨idAt 12, idAt 12⟩ [⟨40, 50⟩], .whole⟩ := by decide +kernel
example : inherited 15 = .error .invalid := by decide +kernel
example : inherited 23 = .error .unavailable := by decide +kernel

private def competing : Result (Option Info.Reference) := do
  let t ← target (← catalog 28) arg.die
  link { t.die with attrs := ⟨0x47, 0x11, .unsigned 28⟩ :: t.die.attrs }

example : competing = .error .ambiguous := by decide +kernel

end Silmaril.Dwarf.Bindings.Projection.Examples
