module

import Silmaril.Dwarf.Bindings.Transfer.Thms

namespace Silmaril.Dwarf.Bindings.Transfer.Examples

deriving instance DecidableEq for Except

-- The return PC is just outside the caller. The pointer object is at 29.
-- Target = breg0 + 0, argument in register 1 with a separate literal call value.
private def sections (attr op : UInt8) : Info.Sections
  | .info => some ⟨#[31, 0, 0, 0, 5, 0, 1, 1, 0, 0, 0, 0,
      1, 2, 40, 10, 3, 50, 29, 2, 0x70, 0, 4, 1, 0x51, 1, op, 32, 0, 5, 0, 6, 7, 0, 0]⟩
  | .abbrev => some ⟨#[
      1, 0x11, 1, 0, 0,
      2, 0x2e, 1, 0x11, 1, 0x12, 0x0b, 0, 0,
      3, 0x48, 1, 0x7d, 1, 0x7f, 0x11, attr, 1, 0x18, 0, 0,
      4, 0x49, 0, 2, 0x18, 0x7e, 0x18, 0x80, 1, 0x11, 0, 0,
      5, 0x34, 0, 0, 0, 6, 0x2e, 1, 0, 0, 7, 5, 0, 0, 0, 0]⟩
  | _ => none

private def idAt (pos : Nat) : DieId := ⟨0, pos⟩
private def machine : Location.Machine where
  size := .byte
  pc := 48
  reg r := if r = 0 then some 101 else if r = 1 then some 7 else none
  mem _ := none

private def argument : Argument :=
  ⟨idAt 22, some (idAt 32), ⟨8, 7, some [⟨.register 1, 8, 0⟩]⟩⟩

private def event : Event :=
  ⟨idAt 16, 48, some 50, [⟨idAt 13, idAt 13⟩], false,
    .indirect (some (idAt 29)) 101, [argument]⟩

private def check (e : Event) (kind literal : UInt8) : Checked Unit := do
  let bytes := sections kind literal
  let units ← (Info.decode .standard .little bytes 0 .info).mapError
    (fun err => CheckError.binding (Projection.problem err))
  let cat : Info.Catalog := { units }
  let s : Snapshot := ⟨cat, .ofSections cat (fun _ => bytes), machine, none, false⟩
  Transfer.validate s .standard [idAt 16] (.returnAddress 50) (.ok e)

example : check event 0x83 0x37 = .ok () := by decide +kernel
example : check event 0x84 0x37 = .ok () := by decide +kernel
example : check event 0x83 0x38 = .error (.binding .mismatch) := by decide +kernel
example : check event 0x83 0xff = .error (.binding .unsupported) := by decide +kernel
example : check { event with pc := 47 } 0x84 0x37 = .error (.binding .mismatch) :=
  by decide +kernel
example : check { event with callee := .indirect (some (idAt 29)) 102 } 0x83 0x37 =
    .error (.binding .mismatch) := by decide +kernel
example : check { event with args := [] } 0x83 0x37 = .error (.binding .incomplete) :=
  by decide +kernel

example : check { event with returnPc := none } 0x83 0x37 = .error (.binding .incomplete) :=
  by decide +kernel

-- Bare register targets are a producer convention. It never applies to a call value.
private def bare (allow : Bool) (attr : Nat) : Checked Nat := do
  let bytes := sections 0x83 0x37
  let units ← (Info.decode .standard .little bytes 0 .info).mapError
    (fun err => CheckError.binding (Projection.problem err))
  let cat : Info.Catalog := { units }
  let t ← (Projection.target cat (idAt 16)).mapError CheckError.binding
  let s : Snapshot := ⟨cat, .ofSections cat (fun _ => bytes), machine, none, allow⟩
  scalar s t ⟨attr, 0x18, .octets [0x50]⟩

example : bare false 0x83 = .error (.binding .unsupported) := by decide +kernel
example : bare true 0x83 = .ok 101 := by decide +kernel
example : bare true 0x7e = .error (.binding .unsupported) := by decide +kernel

private def competing (second : Nat) : Result CallOrigin := do
  let units ← (Info.decode .standard .little (sections 0x83 0x37) 0 .info).mapError
    Projection.problem
  let cat : Info.Catalog := { units }
  let t ← Projection.target cat (idAt 16)
  let alt : Info.Attribute := if second = 0x84 then ⟨0x84, 0x18, .octets [0x31]⟩
    else ⟨0x7f, 0x11, .unsigned 31⟩
  let attrs := [⟨0x83, 0x18, .octets [0x30]⟩, alt]
  Projection.callOrigin cat { t with die := { t.die with attrs } }

example : competing 0x84 = .error .conflict := by decide +kernel
example : competing 0x7f = .error .conflict := by decide +kernel

end Silmaril.Dwarf.Bindings.Transfer.Examples
