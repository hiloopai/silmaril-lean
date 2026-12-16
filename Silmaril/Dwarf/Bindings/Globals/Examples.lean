module

import Silmaril.Dwarf.Bindings.Globals.Thms
meta import Silmaril.Dwarf.Bindings.Globals.Defs

namespace Silmaril.Dwarf.Bindings.Globals.Examples

deriving instance DecidableEq for Except

-- File-scope declaration at 12, memory definition at 15, unrelated "x" at 20.
private def sections (ref : UInt8) : Info.Sections
  | .info => some ⟨#[21, 0, 0, 0, 4, 0, 0, 0, 0, 0, 1,
      1, 2, 120, 0, 3, ref, 2, 3, 80, 4, 120, 0, 7, 0]⟩
  | .abbrev => some ⟨#[
      1, 0x11, 1, 0, 0,
      2, 0x34, 0, 3, 8, 0x3c, 0x19, 0, 0,
      3, 0x34, 0, 0x47, 0x11, 2, 0x18, 0, 0,
      4, 0x34, 0, 3, 8, 0x1c, 0x0b, 0, 0, 0]⟩
  | _ => none

private def die (n : Nat) : DieId := ⟨0, n⟩

private def catalog (ref : UInt8) : Result Info.Catalog := do
  let units ← (Info.decode .standard .little (sections ref) 0 .info).mapError Projection.problem
  return { units }

private def query (ref : UInt8) (decl : Bool) (key : Key) : Result DieId := do
  let cat ← catalog ref
  let root ← Projection.target cat (die 11)
  return (← find (collect cat .standard {} root) decl key).id

#guard query 12 true (.name "x") = .ok (die 12)
#guard query 12 false (.name "x") = .error .ambiguous
#guard query 12 false (.instanceId (die 12)) = .error .absent
#guard query 12 false (.source (die 12)) = .ok (die 15)
#guard query 20 false (.instanceId (die 15)) = .error .conflict

private def check (id src pc value : Nat) (place : Location.Place) : Except CheckError Unit := do
  let cat ← (catalog 12).mapError CheckError.binding
  let root ← (Projection.target cat (die 11)).mapError CheckError.binding
  let m : Location.Machine := {
    size := .byte, pc := 30, reg := fun _ => none, mem := fun _ => some 7 }
  let expected : Location.Expected := ⟨8, value, some [⟨place, 8, 0⟩]⟩
  Globals.validate cat .standard (.ofSections cat (fun _ => sections 12)) root
    (.instanceId (die id)) .unsigned m (.ok ⟨pc, ⟨die id, die src⟩, .variable, expected⟩)

#guard check 15 12 30 7 (.memory 80) = .ok ()
#guard check 15 12 30 7 (.memory 81) = .error (.binding .mismatch)
#guard check 15 12 30 8 (.memory 80) = .error (.binding .mismatch)
#guard check 15 12 31 7 (.memory 80) = .error (.binding .mismatch)
#guard check 20 20 30 7 .value = .ok ()

-- A successful storage check cannot be evidence for a non-defining declaration.
example {cat : Info.Catalog} {p : Info.Profile} {src : SectionInputs} {pin : Info.Target}
    {key : Key} {mode : Constant.Mode} {m : Location.Machine} {e : Event}
    (ok : Globals.validate cat p src pin key mode m (.ok e) = .ok ()) :
    ∃ b : Row, e.entity = b.entity ∧ b.declaration = false := by
  obtain ⟨_, b, _, _, _, _, h, eq, _, _, obj, _⟩ := validate_sound ok
  exact ⟨b, (Except.ok.inj eq) ▸ obj, h⟩

end Silmaril.Dwarf.Bindings.Globals.Examples
