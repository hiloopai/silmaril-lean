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
-- Even if the candidate's image and its metadata are edited together, no
-- table whatsoever can certify the changed opcode, immediate or padding.
example (f : Registers → Option Row) : ¬ Certificate (image.set 1 0xc0) f :=
  fun c => (by decide : image.set 1 0xc0 ≠ lengthBytes) c.imageEq

example (f : Registers → Option Row) : ¬ Certificate (image.set 3 8) f :=
  fun c => (by decide : image.set 3 8 ≠ lengthBytes) c.imageEq

example (f : Registers → Option Row) : ¬ Certificate (image.set 31 1) f :=
  fun c => (by decide : image.set 31 1 ≠ lengthBytes) c.imageEq

-- Same labels, byte image, fetch count and choice count, wrong divisor.
private def editShift (s : Registers) : Option Row :=
  if s.pc == 0 then some ⟨4, 2, .next ⟨4, 8, s.di / 256, s.ax, s.di / 256 == 0⟩⟩
  else summary s

example : ¬ Certificate image editShift := by
  intro c
  have bad := (c.shift0 128 0 false).2
  cases bad

-- Keep the register effect but claim an extra fetch on a fall-through.
private def editFetch (s : Registers) : Option Row :=
  (summary s).map fun r => if s.pc == 9 then { r with fetched := 2 } else r

example : ¬ Certificate image editFetch := by
  intro c
  have bad := (c.fall9 0 1).2
  cases bad

private def editOps (pc : Nat) (ops : List Varint.Op) : List Varint.Instr :=
  Varint.code.map fun i => if i.pc == pc then { i with ops } else i

private def badShift := editOps 0
  (.binary .INT_AND (.u 0x6e800 4) (.k 4 8) (.k 4 63) :: Varint.ops0.drop 1)
private def badJump := editOps 9 [.CBRANCH 31 .ZF]

example : ¬ Accepts image badShift :=
  fun h => (by decide : badShift ≠ Packets.code) h.2.1

example : ¬ Accepts image badJump :=
  fun h => (by decide : badJump ≠ Packets.code) h.2.1

private def movedPacket := Varint.code.map fun i => if i.pc == 26 then { i with pc := 27 } else i

example : ¬ Accepts image movedPacket :=
  fun h => (by decide : movedPacket ≠ Packets.code) h.2.1

example : runCandidate badJump 0 m = .error .badPC := rfl
example : runCandidate badShift 128 m = .ok (1, m) := rfl
example : (invoke image m 32 128 0 false).map (observe m) = .ok (2, m) := rfl

-- A full flag comparison would fail against the Sail C default.
example : (Varint.execute Varint.code 32 0 { rdi := 0, of_ := 1 }).map
    (fun r => (r.rax, r.of_)) = .ok (1, 1) := rfl


run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``image_matches, ``certified, ``certificate_unique, ``accepted, ``candidate_sound, ``retired, ``linked_exists, ``linked_byte, ``fuel_stable, ``sound, ``registers_agree,
      ``same_behaviors, ``domain_mono, ``translation_mono, ``length_mono] do
    let used ← Lean.collectAxioms name
    for ax in used do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
    Lean.logInfo m!"{name} depends on {used}"

end Silmaril.Machine.Ghidra.Oracle
