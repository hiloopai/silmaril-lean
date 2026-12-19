module

public import Silmaril.Machine.AArch64.Fixtures.Defs
public import Silmaril.Machine.AArch64.Step.Thms
public import Silmaril.Machine.AArch64.Decode.Thms
public import Silmaril.Machine.AArch64.State.Thms

/-!
# AArch64 fixture `sat_add_u32`: proofs

Proofs for `Silmaril.Machine.AArch64.Fixtures.Thms`.

Method. The proof has two halves that do not depend on each other.

* **The run is three executed instructions.** `fetch_0`, `fetch_4`, `fetch_8` read the three
  words from the image by the recipe of `Silmaril.Machine.AArch64.Memory.Image.Thms`.
  `step_adds`, `step_csinv`, `step_ret` turn a step at each of the three addresses into
  `Instr.exec` of the decoded instruction (`MState.step_of_fetch_decode`). ADDS and CSINV
  keep the memory and add 4 to the PC, so the next step is at the next word.
  `steps_of_exec` chains the three steps; `run_of_exec` and `inside_of_exec` restate the
  chain as a run and as the certificate that each PC is in the code. Nothing here looks at
  the values in the registers.
* **The three executed instructions compute the specification.** `exec_three` composes the
  three results of `Instr.exec`. The register state is brought to the form of
  `SatAddU32.final` in two steps. `select_eq_spec`: the value CSINV writes is
  `satAddU32Spec`. ADDS writes the wrapped sum `a + b` and sets C exactly when
  `2^32 ≤ a + b` as natural numbers (`addWithCarry_false_c`); CC holds when C is 0
  (`condHolds_cc`); and the wrapped sum is below `a` exactly when the sum does not fit in 32
  bits. So CSINV keeps the sum when it fits and writes NOT WZR, all ones, when it does not.
  `collapse`: the second write to X0 replaces the first, the flags written by ADDS stay,
  and of the three writes to the PC the last one stays.

`run_eq` and `returns` put the halves together.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32

open Silmaril.Machine
open Silmaril.Machine.AArch64
open Silmaril.Machine.AArch64.SatAddU32
open Silmaril.Process (Memory)

/-! ## The three words -/

/-- The bytes `00 00 01 2b` at `0x1000` are the word `0x2b010000`. -/
theorem fetch_0 : fetch memory 0x1000#64 = some 0x2b010000#32 := by
  simp only [aarch64_image]
  decide

/-- The bytes `00 30 9f 5a` at `0x1004` are the word `0x5a9f3000`. -/
theorem fetch_4 : fetch memory 0x1004#64 = some 0x5a9f3000#32 := by
  simp only [aarch64_image]
  decide

/-- The bytes `c0 03 5f d6` at `0x1008` are the word `0xd65f03c0`. -/
theorem fetch_8 : fetch memory 0x1008#64 = some 0xd65f03c0#32 := by
  simp only [aarch64_image]
  decide

/-- The memory holds the fixture's three words at `base`: word `i` at `base + 4 * i`. -/
theorem loaded (i : Nat) (h : i < satAddU32.words.length) :
    fetch memory (base + BitVec.ofNat 64 (4 * i)) = some satAddU32.words[i] :=
  match i, h with
  | 0, _ => fetch_0
  | 1, _ => fetch_4
  | 2, _ => fetch_8

/-! ## The run is three executed instructions -/

/-- A step at `0x1000` in the fixture's memory executes `ADDS W0, W0, W1`. -/
theorem step_adds {m : MState} (held : m.memory = memory) (at_pc : m.core.pc = 0x1000#64) :
    m.step = (Instr.addSubShifted .w32 .add true 0#5 0#5 1#5 .lsl 0#6).exec m :=
  MState.step_of_fetch_decode (by rw [held, at_pc]; exact fetch_0) decode_2b010000
    (by rw [at_pc]; decide) nofun

/-- A step at `0x1004` in the fixture's memory executes `CSINV W0, W0, WZR, CC`. -/
theorem step_csinv {m : MState} (held : m.memory = memory) (at_pc : m.core.pc = 0x1004#64) :
    m.step = (Instr.condSelect .w32 .csinv 0#5 0#5 31#5 0b0011#4).exec m :=
  MState.step_of_fetch_decode (by rw [held, at_pc]; exact fetch_4) decode_5a9f3000
    (by rw [at_pc]; decide) nofun

/-- A step at `0x1008` in the fixture's memory executes `RET`. -/
theorem step_ret {m : MState} (held : m.memory = memory) (at_pc : m.core.pc = 0x1008#64) :
    m.step = (Instr.ret 30#5).exec m :=
  MState.step_of_fetch_decode (by rw [held, at_pc]; exact fetch_8) decode_d65f03c0
    (by rw [at_pc]; decide) nofun

/-- From a state at `base` in the fixture's memory, the three steps are the three executed
instructions, and the second and third are at `0x1004` and `0x1008`. -/
theorem steps_of_exec {s : State} (entered : s.pc = base) {m1 m2 m3 : MState}
    (adds : (Instr.addSubShifted .w32 .add true 0#5 0#5 1#5 .lsl 0#6).exec ⟨s, memory⟩ =
      .retired m1)
    (csinv : (Instr.condSelect .w32 .csinv 0#5 0#5 31#5 0b0011#4).exec m1 = .retired m2)
    (ret : (Instr.ret 30#5).exec m2 = .retired m3) :
    (⟨s, memory⟩ : MState).step = .retired m1 ∧ m1.core.pc = 0x1004#64 ∧
      m1.step = .retired m2 ∧ m2.core.pc = 0x1008#64 ∧ m2.step = .retired m3 := by
  have first := (step_adds rfl entered).trans adds
  have frame1 : m1.memory = memory ∧ m1.core.pc = 0x1004#64 := by
    rw [Instr.exec_adds] at adds
    cases adds
    refine ⟨rfl, ?_⟩
    change s.pc + 4 = 0x1004#64
    rw [entered]
    rfl
  have second := (step_csinv frame1.1 frame1.2).trans csinv
  have frame2 : m2.memory = memory ∧ m2.core.pc = 0x1008#64 := by
    rw [Instr.exec_csinv] at csinv
    cases csinv
    refine ⟨frame1.1, ?_⟩
    change m1.core.pc + 4 = 0x1008#64
    rw [frame1.2]
    rfl
  exact ⟨first, frame1.2, second, frame2.2, (step_ret frame2.1 frame2.2).trans ret⟩

/-- A retired step is one step of a run. -/
theorem run_succ_of_step {m next : MState} (h : m.step = .retired next) (n : Nat) :
    Execution.run MState.stepOpt (n + 1) m = Execution.run MState.stepOpt n next := by
  rw [Execution.run_succ, MState.stepOpt_eq_some_iff.mpr h, Option.bind_some]

/-- The run of three steps from `base` is the three executed instructions in sequence. -/
theorem run_of_exec {s : State} (entered : s.pc = base) {m1 m2 m3 : MState}
    (adds : (Instr.addSubShifted .w32 .add true 0#5 0#5 1#5 .lsl 0#6).exec ⟨s, memory⟩ =
      .retired m1)
    (csinv : (Instr.condSelect .w32 .csinv 0#5 0#5 31#5 0b0011#4).exec m1 = .retired m2)
    (ret : (Instr.ret 30#5).exec m2 = .retired m3) :
    Execution.run MState.stepOpt 3 ⟨s, memory⟩ = some m3 := by
  obtain ⟨first, -, second, -, third⟩ := steps_of_exec entered adds csinv ret
  rw [run_succ_of_step first, run_succ_of_step second, run_succ_of_step third,
    Execution.run_zero]

/-- Before each of the three steps the PC is in the code: `0x1000`, `0x1004`, `0x1008`. -/
theorem inside_of_exec {s : State} (entered : s.pc = base) {m1 m2 m3 : MState}
    (adds : (Instr.addSubShifted .w32 .add true 0#5 0#5 1#5 .lsl 0#6).exec ⟨s, memory⟩ =
      .retired m1)
    (csinv : (Instr.condSelect .w32 .csinv 0#5 0#5 31#5 0b0011#4).exec m1 = .retired m2)
    (ret : (Instr.ret 30#5).exec m2 = .retired m3) :
    Execution.SafePrefixes MState.stepOpt (fun m => satAddU32.Covers base m.core.pc) 3
      ⟨s, memory⟩ := by
  obtain ⟨first, at_4, second, at_8, third⟩ := steps_of_exec entered adds csinv ret
  refine .cons ?_ (MState.stepOpt_eq_some_iff.mpr first)
    (.cons ?_ (MState.stepOpt_eq_some_iff.mpr second)
      (.cons ?_ (MState.stepOpt_eq_some_iff.mpr third) (.zero _ _ _)))
  · change satAddU32.Covers base s.pc
    rw [entered]
    decide
  · rw [at_4]
    decide
  · rw [at_8]
    decide

/-! ## The three executed instructions compute the specification -/

/-- Two 32-bit writes to X0 with a flag write and PC writes between and after them: the
second value stays in X0, the flags stay, and the last PC stays. -/
theorem collapse (s : State) (v v' : BitVec 32) (f : NZCV) (p p' q : BitVec 64) :
    (((((s.writeX .w32 0#5 v).setNZCV f).setPC p).writeX .w32 0#5 v').setPC p').setPC q =
      ((s.writeX .w32 0#5 v').setNZCV f).setPC q := by
  simp [State.writeX_of_ne _ _ (show (0#5 : Reg) ≠ 31#5 by decide), State.setNZCV, State.setPC,
    RegisterFile.write_shadow]

/-- What CSINV selects after ADDS is the specification: the sum when the carry is clear, and
NOT of the zero register, all ones, when it is set. -/
theorem select_eq_spec (a b : BitVec 32) :
    (if condHolds 0b0011#4 (addWithCarry a b false).2 then (addWithCarry a b false).1
      else ~~~(0#32)) = satAddU32Spec a b := by
  have wrapped : a + b < a ↔ 2 ^ 32 ≤ a.toNat + b.toNat := by
    rw [BitVec.lt_def, BitVec.toNat_add]
    have := a.isLt
    have := b.isLt
    omega
  rw [condHolds_cc, addWithCarry_false_c, addWithCarry_false_fst, satAddU32Spec]
  by_cases carry : 2 ^ 32 ≤ a.toNat + b.toNat
  · rw [ite_eq_left (wrapped.mpr carry), decide_eq_true carry]
    rfl
  · rw [ite_eq_right (mt wrapped.mp carry), decide_eq_false carry]
    rfl

/-- The three instructions, executed in sequence from any state and with any memory, give
`final`. -/
theorem exec_three (s : State) (mem : Memory) :
    ∃ m1 m2,
      (Instr.addSubShifted .w32 .add true 0#5 0#5 1#5 .lsl 0#6).exec ⟨s, mem⟩ = .retired m1 ∧
      (Instr.condSelect .w32 .csinv 0#5 0#5 31#5 0b0011#4).exec m1 = .retired m2 ∧
      (Instr.ret 30#5).exec m2 = .retired ⟨final s, mem⟩ := by
  refine ⟨_, _, Instr.exec_adds .., Instr.exec_csinv .., ?_⟩
  rw [Instr.exec_ret]
  refine congrArg (fun core => Outcome.retired ⟨core, mem⟩) ?_
  simp only [show (0#6).toNat = 0 from rfl, shiftReg_lsl_zero, State.readX_setPC,
    State.readX_setNZCV, State.setPC_nzcv, State.setNZCV_nzcv, State.readX_zr,
    State.readX_writeX_same _ (show (0#5 : Reg) ≠ 31#5 by decide),
    Width.setWidth_setWidth_64 .w32,
    State.readX_writeX_other _ (show (30#5 : Reg) ≠ 0#5 by decide), select_eq_spec, collapse]
  rfl

/-! ## Entry to RET -/

/-- From any state at `base`, three steps give `final`. -/
theorem run_eq (s : State) (entered : s.pc = base) :
    Execution.run MState.stepOpt 3 ⟨s, memory⟩ = some ⟨final s, memory⟩ := by
  obtain ⟨m1, m2, adds, csinv, ret⟩ := exec_three s memory
  exact run_of_exec entered adds csinv ret

/-- From any state at `base` whose X30 is not an address of the code, the fixture returns
after three instructions in `final`. -/
theorem returns (s : State) (entered : s.pc = base)
    (outside : ¬ satAddU32.Covers base (s.readX .w64 30#5)) :
    satAddU32.Returns base 3 ⟨s, memory⟩ ⟨final s, memory⟩ := by
  obtain ⟨m1, m2, adds, csinv, ret⟩ := exec_three s memory
  exact
    { entered := entered
      loaded := loaded
      ran := run_of_exec entered adds csinv ret
      inside := inside_of_exec entered adds csinv ret
      returned := rfl
      outside := outside }

/-! ## The specification on natural numbers, and the step after the return -/

/-- `satAddU32Spec` as natural numbers: the sum, capped at `2^32 - 1`. -/
theorem spec_toNat (a b : BitVec 32) :
    (satAddU32Spec a b).toNat = min (a.toNat + b.toNat) (2 ^ 32 - 1) := by
  have := a.isLt
  have := b.isLt
  rw [satAddU32Spec]
  split
  · next wrapped =>
    rw [BitVec.lt_def, BitVec.toNat_add] at wrapped
    rw [show (0xFFFFFFFF#32).toNat = 2 ^ 32 - 1 from rfl]
    omega
  · next kept =>
    rw [BitVec.lt_def, BitVec.toNat_add] at kept
    rw [BitVec.toNat_add]
    omega

/-- A step at `returnAddress` in the fixture's memory is a fetch fault: no region is there. -/
theorem step_at_return (s : State) (at_return : s.pc = returnAddress) :
    (⟨s, memory⟩ : MState).step = .fetchFault :=
  MState.step_fetchFault_of_not_executable (m := ⟨s, memory⟩) (by
    change ¬ memory.Permitted .execute s.pc.toNat 4
    rw [at_return]
    decide)

end Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32
