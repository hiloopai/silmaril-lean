module

import Silmaril.Machine.AArch64.Fixtures.Thms
import Silmaril.Machine.AArch64.Litmus.Thms
import Silmaril.Machine.AArch64.Rel.Thms
import Silmaril.Machine.AArch64.Rel.Examples.Thms

open Silmaril.Machine Silmaril.Machine.AArch64

-- The fixture `sat_add_u32`: every word decodes, and to the three expected instructions.
example : (satAddU32.words.map decode).all Option.isSome = true := by decide
example : none ∉ satAddU32.words.map decode := by decide

example :
    satAddU32.words.map decode =
      [some (.addSubShifted .w32 .add true 0 0 1 .lsl 0),
       some (.condSelect .w32 .csinv 0 0 31 0b0011#4), some (.ret 30)] :=
  satAddU32_decodes

-- The bytes in memory, written out by hand: each word least significant byte first.
private def codeBytes : Image :=
  [(0x1000, [0x00, 0x00, 0x01, 0x2b, 0x00, 0x30, 0x9f, 0x5a, 0xc0, 0x03, 0x5f, 0xd6])]

private def codeRegions : List Silmaril.Process.Region :=
  [{ base := 0x1000, size := 12, permissions := ⟨true, false, true⟩ }]

example : satAddU32.image SatAddU32.base [] = codeBytes := by decide
example : satAddU32.regions SatAddU32.base [] = codeRegions := by decide

-- The fixture memory is well-formed, by the theorem and by the check itself.
example : SatAddU32.memory.WellFormed 4 := SatAddU32.memory_wellFormed
example : Image.wellFormed 4 codeRegions codeBytes = true := by decide
example : (Image.memory codeRegions codeBytes).WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

-- Negative: an image that lacks the last mapped byte is not well-formed.
private def shortBytes : Image :=
  [(0x1000, [0x00, 0x00, 0x01, 0x2b, 0x00, 0x30, 0x9f, 0x5a, 0xc0, 0x03, 0x5f])]

example : Image.wellFormed 4 codeRegions shortBytes = false := by decide
example : ¬ (Image.memory codeRegions shortBytes).WellFormed 4 :=
  fun wellFormed => absurd (Image.wellFormed_iff.mpr wellFormed) (by decide)

-- Negative: the other three conditions of the check.
example : Image.wellFormed 0 codeRegions codeBytes = false := by decide
example : Image.wellFormed 8 codeRegions codeBytes = false := by decide
example : Image.wellFormed 4 (codeRegions ++ codeRegions) codeBytes = false := by decide

-- All inputs: entry to RET at a fresh symbolic state.
example (s : State) (entered : s.pc = SatAddU32.base)
    (outside : ¬ satAddU32.Covers SatAddU32.base (s.readX .w64 30#5)) :
    satAddU32.Returns SatAddU32.base 3 ⟨s, SatAddU32.memory⟩
      ⟨SatAddU32.final s, SatAddU32.memory⟩ :=
  SatAddU32.returns s entered outside

example (s : State) (entered : s.pc = 0x1000#64) (a b : BitVec 32)
    (w0 : s.readX .w32 0#5 = a) (w1 : s.readX .w32 1#5 = b) :
    (Execution.run MState.stepOpt 3 ⟨s, SatAddU32.memory⟩).map SatAddU32.observe =
      some ⟨(if a + b < a then 0xFFFFFFFF#32 else a + b).setWidth 64,
        (Spec.addWithCarry a b false).2, s.readX .w64 30#5⟩ := by
  rw [SatAddU32.run_eq s entered, Option.map_some, SatAddU32.observe,
    SatAddU32.final_x0, SatAddU32.final_nzcv, SatAddU32.final_pc, w0, w1]
  rfl

-- The seven rows: X0 and X1 at entry; all of X0, N Z C V and the PC at return.
private def row (x0 x1 : BitVec 64) : Option SatAddU32.Observed :=
  (Execution.run MState.stepOpt 3 ⟨SatAddU32.entry x0 x1, SatAddU32.memory⟩).map
    SatAddU32.observe

example : row 0x2 0x3 = some ⟨0x5, ⟨false, false, false, false⟩, 0x4000⟩ :=
  SatAddU32.run_small
example : row 0x5 0x0 = some ⟨0x5, ⟨false, false, false, false⟩, 0x4000⟩ :=
  SatAddU32.run_zero_argument
example : row 0x7FFFFFFF 0x1 = some ⟨0x0000000080000000, ⟨true, false, false, true⟩, 0x4000⟩ :=
  SatAddU32.run_signed_overflow
example : row 0xFFFFFFFE 0x1 = some ⟨0x00000000FFFFFFFF, ⟨true, false, false, false⟩, 0x4000⟩ :=
  SatAddU32.run_max_not_saturated
example :
    row 0xDEADBEEFFFFFFFFF 0x1 =
      some ⟨0x00000000FFFFFFFF, ⟨false, true, true, false⟩, 0x4000⟩ :=
  SatAddU32.run_saturated_zero
example :
    row 0xFFFFFFFF 0x0123456700000002 =
      some ⟨0x00000000FFFFFFFF, ⟨false, false, true, false⟩, 0x4000⟩ :=
  SatAddU32.run_saturated_nonzero
example :
    row 0x80000000 0x80000000 = some ⟨0x00000000FFFFFFFF, ⟨false, true, true, true⟩, 0x4000⟩ :=
  SatAddU32.run_saturated_both_top

-- The C result for the same 32-bit arguments.
example : satAddU32Spec 0x2 0x3 = 0x5 := by decide
example : satAddU32Spec 0x5 0x0 = 0x5 := by decide
example : satAddU32Spec 0x7FFFFFFF 0x1 = 0x80000000 := by decide
example : satAddU32Spec 0xFFFFFFFE 0x1 = 0xFFFFFFFF := by decide
example : satAddU32Spec 0xFFFFFFFF 0x1 = 0xFFFFFFFF := by decide
example : satAddU32Spec 0xFFFFFFFF 0x2 = 0xFFFFFFFF := by decide
example : satAddU32Spec 0x80000000 0x80000000 = 0xFFFFFFFF := by decide

-- The C result as natural numbers: the sum capped at the largest 32-bit number.
example (a b : BitVec 32) :
    (satAddU32Spec a b).toNat = min (a.toNat + b.toNat) 4294967295 :=
  satAddU32Spec_toNat a b

-- After the return nothing more retires in the memory of the examples: a fourth step is a
-- fetch fault at the unmapped return address.
example (x0 x1 : BitVec 64) :
    (⟨SatAddU32.final (SatAddU32.entry x0 x1), SatAddU32.memory⟩ : MState).step = .fetchFault :=
  SatAddU32.step_after_return x0 x1

-- `Returns` starts at the first word, in a memory that holds the fixture's words.
example (x0 x1 : BitVec 64) :
    (SatAddU32.entry x0 x1).pc = 0x1000#64 ∧
      fetch SatAddU32.memory (0x1000#64 + BitVec.ofNat 64 (4 * 2)) = some 0xd65f03c0#32 :=
  ⟨(SatAddU32.entry_returns x0 x1).entered, (SatAddU32.entry_returns x0 x1).loaded 2 (by decide)⟩

-- Negative: a row with a wrong X0 literal is refuted. The first is off by one; the second
-- keeps the junk that X0 had in bits 63:32 at entry.
example : row 0x2 0x3 ≠ some ⟨0x6, ⟨false, false, false, false⟩, 0x4000⟩ := by
  rw [show row 0x2 0x3 = _ from SatAddU32.run_small]
  decide

example :
    row 0xDEADBEEFFFFFFFFF 0x1 ≠
      some ⟨0xDEADBEEFFFFFFFFF, ⟨false, true, true, false⟩, 0x4000⟩ := by
  rw [show row 0xDEADBEEFFFFFFFFF 0x1 = _ from SatAddU32.run_saturated_zero]
  decide

-- The litmus test `w-zero-ext` passes, and X0 after it is the 64-bit literal.
example : wZeroExt.Passes := wZeroExt_passes
example : wZeroExt.initial.step = .retired ⟨wZeroExtAfter, wZeroExt.memory⟩ := wZeroExt_passes
example : wZeroExt.words = [0x0b020020#32] := by decide
example : wZeroExt.core.pc = wZeroExt.base := wZeroExt_entry
example : wZeroExt.memory.WellFormed 4 := wZeroExt_memory_wellFormed
example : wZeroExtAfter.readX .w64 0#5 = 0x0000000080000000#64 := by decide
example : wZeroExtAfter.readX .w64 0#5 ≠ 0x1234567880000000#64 := by decide
example : wZeroExtAfter.readX .w64 0#5 ≠ 0xFFFFFFFF80000000#64 := by decide

-- The rules agree with the runner, for one decoded instruction and for a whole step. The
-- two statements are written out: an axiom check alone passes whatever a theorem says.
example {instr : Instr} {m : MState} {o : Outcome} : ExecRel instr m o ↔ instr.exec m = o :=
  ExecRel.iff_exec
example {m : MState} {o : Outcome} : Step m o ↔ m.step = o := Step.iff_step

-- One worked example for each rule of `Step`: a misaligned PC, a word that does not decode,
-- the last instruction address, and an ADDS that is executed.
example : Step ⟨Step.Examples.core0.setPC 0x1002#64, Step.Examples.memory⟩ .fetchFault :=
  Rel.Examples.step_accepts_misaligned
example :
    Step ⟨Step.Examples.core0.setPC 0x100C#64, Step.Examples.memory⟩
      (.unsupported 0x00000000#32) :=
  Rel.Examples.step_accepts_undecoded
example :
    Step ⟨Step.Examples.core0.setPC 0xFFFFFFFFFFFFFFFC#64, Step.Examples.memory⟩
      (.unsupported 0xd65f03c0#32) :=
  Rel.Examples.step_accepts_last_address
example :
    Step ⟨Step.Examples.core0, Step.Examples.memory⟩
      (.retired ⟨Step.Examples.core1, Step.Examples.memory⟩) :=
  Rel.Examples.step_accepts_adds

-- Negative: wrong outcomes that the rules of `Step` refuse. At the last instruction address
-- nothing retires; at a misaligned PC nothing is `unsupported`; the ADDS at `0x1000` does
-- not end like the RET two words later.
example (next : MState) :
    ¬ Step ⟨Step.Examples.core0.setPC 0xFFFFFFFFFFFFFFFC#64, Step.Examples.memory⟩
      (.retired next) :=
  Rel.Examples.step_rejects_retired_last_address next
example (word : BitVec 32) :
    ¬ Step ⟨Step.Examples.core0.setPC 0x1002#64, Step.Examples.memory⟩ (.unsupported word) :=
  Rel.Examples.step_rejects_unsupported_misaligned word
example :
    ¬ Step ⟨Step.Examples.core0, Step.Examples.memory⟩
      (.retired ⟨Step.Examples.core0.setPC 0x4000#64, Step.Examples.memory⟩) :=
  Rel.Examples.step_rejects_ret_at_adds

-- A new axiom under any of these fails the file.
/--
info: 'Silmaril.Machine.AArch64.SatAddU32.returns' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms SatAddU32.returns

/--
info: 'Silmaril.Machine.AArch64.SatAddU32.run_saturated_nonzero' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms SatAddU32.run_saturated_nonzero

/--
info: 'Silmaril.Machine.AArch64.wZeroExt_passes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms wZeroExt_passes

/--
info: 'Silmaril.Machine.AArch64.Image.wellFormed_iff' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Image.wellFormed_iff

/--
info: 'Silmaril.Machine.AArch64.satAddU32_decodes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms satAddU32_decodes

/--
info: 'Silmaril.Machine.AArch64.satAddU32Spec_toNat' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms satAddU32Spec_toNat

/--
info: 'Silmaril.Machine.AArch64.SatAddU32.memory_wellFormed' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms SatAddU32.memory_wellFormed

/--
info: 'Silmaril.Machine.AArch64.SatAddU32.final_x0' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms SatAddU32.final_x0

/--
info: 'Silmaril.Machine.AArch64.SatAddU32.final_other' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms SatAddU32.final_other

/--
info: 'Silmaril.Machine.AArch64.SatAddU32.final_nzcv' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms SatAddU32.final_nzcv

/--
info: 'Silmaril.Machine.AArch64.SatAddU32.step_after_return' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms SatAddU32.step_after_return

/--
info: 'Silmaril.Machine.AArch64.SatAddU32.run_zero_argument' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms SatAddU32.run_zero_argument

/--
info: 'Silmaril.Machine.AArch64.wZeroExt_decodes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms wZeroExt_decodes

/--
info: 'Silmaril.Machine.AArch64.wZeroExt_memory_wellFormed' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms wZeroExt_memory_wellFormed

/--
info: 'Silmaril.Machine.AArch64.ExecRel.iff_exec' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms ExecRel.iff_exec

/--
info: 'Silmaril.Machine.AArch64.Step.iff_step' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Step.iff_step
