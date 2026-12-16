module

import Silmaril.Dwarf.Bindings.CallData.Thms
meta import Silmaril.Dwarf.Bindings.CallData.Defs

namespace Silmaril.Dwarf.Bindings.CallData.Examples

deriving instance DecidableEq for Except

-- An instruction-only v5 site. Register 1 passes a pointer. Two separate
-- scalar expressions claim the address and the contents of the pointee.
private def sections (address value : UInt8) : Info.Sections
  | .info => some ⟨#[25, 0, 0, 0, 5, 0, 1, 1, 0, 0, 0, 0,
      1, 2, 40, 10, 3, 48, 13, 4, 1, 0x51, 1, address, 1, value, 0, 0, 0]⟩
  | .abbrev => some ⟨#[
      1, 0x11, 1, 0, 0,
      2, 0x2e, 1, 0x11, 1, 0x12, 0x0b, 0, 0,
      3, 0x48, 1, 0x81, 1, 1, 0x7f, 0x11, 0, 0,
      4, 0x49, 0, 2, 0x18, 0x85, 1, 0x18, 0x86, 1, 0x18, 0, 0, 0]⟩
  | _ => none

private def die (pos : Nat) : DieId := ⟨0, pos⟩

private def run (loc val : UInt8) (byte : Option UInt8) (data : Option Pointee)
    (strict : Bool := false) : Transfer.Checked Unit := do
  let input := sections loc val
  let units ← (Info.decode .standard .little input 0 .info).mapError
    (fun e => CheckError.binding (Projection.problem e))
  let cat : Info.Catalog := { units }
  let pin ← (Projection.target cat (die 13)).mapError CheckError.binding
  let machine : Location.Machine := {
    size := .byte, pc := 48
    reg := fun r => if r = 1 then some 15 else none
    mem := fun n => if n = 15 then byte else none }
  let s : Transfer.Snapshot := ⟨cat, .ofSections cat (fun _ => input), machine, none, false⟩
  let arg : Transfer.Argument := ⟨die 19, none, ⟨8, 15, some [⟨.register 1, 8, 0⟩]⟩⟩
  let event : Transfer.Event :=
    ⟨die 16, 48, none, [⟨die 13, die 13⟩], false, .direct (die 13), [arg]⟩
  if strict then Transfer.validate s .standard [die 16] (.instruction 48) (.ok event)
  else CallData.validate s .standard pin (.instruction 48) (.ok event) (fun _ => .ok data)

private def known : Option Pointee := some ⟨15, 1, 7⟩

#guard run 0x3f 0x37 (some 7) known = .ok ()
#guard run 0x3e 0x37 (some 7) known = .error (.binding .mismatch)
#guard run 0x3f 0x38 (some 7) known = .error (.binding .mismatch)
#guard run 0x3f 0x37 (some 8) known = .error (.binding .mismatch)
#guard run 0x3f 0x37 none known = .error (.machine (.missingByte 15))
#guard run 0x3f 0x37 (some 7) none = .error (.binding .incomplete)
#guard run 0x3f 0x37 (some 7) known true = .error (.binding .unsupported)

-- Missing evidence never validates a claimed data value.
example {s : Transfer.Snapshot} {t : Info.Target} {arg : Transfer.Argument}
    (ok : check s t arg (.ok none) = .ok ()) : t.die.attribute 0x86 = none := by
  rcases check_sound ok with ⟨_, h⟩ | ⟨_, h, _⟩
  · exact h.2
  · cases h

end Silmaril.Dwarf.Bindings.CallData.Examples
