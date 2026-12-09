module

import Silmaril.Machine.Ghidra.Oracle.Thms
meta import Silmaril.Machine.Ghidra.Oracle.Defs
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

namespace Silmaril.Machine.Ghidra.Oracle

private def slot (target : Nat) : Memory := fun i =>
  if 8 ≤ i ∧ i < 16 then some (target / 256 ^ (i - 8)).toUInt8 else none

private def m : Memory := slot 0x123456789abc

-- No assumptions about the length or existence of a successful return.
example (x ax : UInt64) (zf : Bool) :
    ∃ t, invoke image m 32 x ax zf = .ok t ∧ Varint.runLength x m = .ok (observe m t) :=
  sound m 0x123456789abc 32 ⟨rfl, by decide⟩ (by decide) x ax zf

-- These checks are kernel proofs. In particular, reaching PC 32 is not a return.
example : invoke image (slot 32) 3 0 7 true = .error .exhausted := rfl
example : invoke image (slot 32) 4 0 7 true = .ok ⟨32, 16, 0, 1, true⟩ := rfl
example : invoke (image.set 22 8) m 32 16384 0 false = .error .wrongImage := rfl
example : invoke image m 32 0 0 false true = .error .stopped := rfl
example : invoke image m 32 0 0 false false true = .error .stopped := rfl
example : step m ⟨25, 64, 0, 1, true⟩ = .error .outsideProfile := rfl
example : step m ⟨16, 8, 1, 10, false⟩ = .error .outsideProfile := rfl
example : step (fun i => if i = 15 then none else m i) ⟨32, 8, 0, 1, true⟩ =
    .error .unreadable := rfl
example : step (slot (2^47)) ⟨25, 8, 0, 2, true⟩ = .error .badLink := rfl
example : step (fun _ => none) ⟨11, 8, 2, 1, false⟩ =
    .ok (.next ⟨16, 8, 2, 1, false⟩) := rfl

#guard invoke image m 31 0xffffffffffffffff 0 false matches .error .exhausted
#guard invoke image m 32 0xffffffffffffffff 0 false matches .ok ⟨0x123456789abc, 16, 0, 10, true⟩
#guard image.length == 33

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``retired, ``linked_exists, ``linked_byte, ``fuel_stable, ``sound, ``registers_agree,
      ``same_behaviors, ``domain_mono, ``translation_mono, ``length_mono] do
    let used ← Lean.collectAxioms name
    for ax in used do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} depends on {used}"

end Silmaril.Machine.Ghidra.Oracle
