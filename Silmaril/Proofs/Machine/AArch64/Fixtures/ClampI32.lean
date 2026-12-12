module

public import Silmaril.Machine.AArch64.Fixtures.Defs
public import Silmaril.Machine.AArch64.Step.Thms
public import Silmaril.Machine.AArch64.Decode.Thms
public import Silmaril.Machine.AArch64.State.Thms
public import Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32

/-!
# AArch64 fixture `clamp_i32`: proofs

Proofs for `Silmaril.Machine.AArch64.Fixtures.Thms`.

`clamp_i32` has two ways from its entry to a RET. Which one is taken is decided by the
B.LT at `0x1004`, on the flags of `CMP W0, W1`:

* **taken**, when `x < lo` as signed numbers: `CMP W0, W1` at `0x1000`, `B.LT` at `0x1004`,
  `MOV W0, W1` at `0x1014`, `RET` at `0x1018`. Four instructions.
* **not taken**, otherwise: `CMP W0, W1` at `0x1000`, `B.LT` at `0x1004`, `CMP W0, W2` at
  `0x1008`, `CSEL W0, W0, W2, LE` at `0x100C`, `RET` at `0x1010`. Five instructions.

Method. Each way is proved like `sat_add_u32`
(`Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32`), in two halves that do not depend on
each other.

* **The run is the executed instructions.** `fetch_0` to `fetch_18` read the seven words
  from the image. `step_cmp_lo`, `step_blt`, `step_cmp_hi`, `step_csel`, `step_ret_hi`,
  `step_mov`, `step_ret_lo` turn a step at each of the seven addresses into `Instr.exec` of
  the decoded instruction. `steps_taken_of_exec` and `steps_notTaken_of_exec` chain the
  steps of one way. Unlike the chain of `sat_add_u32`, each needs to know whether the
  condition LT holds on the flags after the first CMP, because the PC after the B.LT
  depends on it: `0x1014` if it holds, `0x1008` if not. `run_taken_of_exec`,
  `run_notTaken_of_exec`, `inside_taken_of_exec`, `inside_notTaken_of_exec` restate the
  chains as runs and as the certificates that each PC is in the code.
* **The executed instructions compute the specification.** `exec_taken`: when `x < lo`, the
  condition LT holds after `CMP W0, W1` (`condHolds_lt_subs`), and the four instructions
  give `ClampI32.final`: MOV writes `lo`, which is the C result. `exec_notTaken`: when not,
  LT does not hold, and the five instructions give `ClampI32.final`: CSEL writes `x` if
  `x ≤ hi` as signed numbers and `hi` if not (`condHolds_le_subs`), which is the C result
  (`select_eq_spec`). `collapse_taken` and `collapse_notTaken` bring the register state to
  the form of `ClampI32.final`: one write to X0, the flags of the last CMP, the last PC.

`returns_below` and `returns_notBelow` put the halves together for each way, and `returns`
and `run_eq` split on `ClampI32.below`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32

open Silmaril.Machine
open Silmaril.Machine.AArch64
open Silmaril.Machine.AArch64.ClampI32
open Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32 (run_succ_of_step)
open Silmaril.Process (Memory)

/-! ## The seven words -/

/-- The bytes `1f 00 01 6b` at `0x1000` are the word `0x6b01001f`. -/
theorem fetch_0 : fetch memory 0x1000#64 = some 0x6b01001f#32 := by
  simp only [aarch64_image]
  decide

/-- The bytes `8b 00 00 54` at `0x1004` are the word `0x5400008b`. -/
theorem fetch_4 : fetch memory 0x1004#64 = some 0x5400008b#32 := by
  simp only [aarch64_image]
  decide

/-- The bytes `1f 00 02 6b` at `0x1008` are the word `0x6b02001f`. -/
theorem fetch_8 : fetch memory 0x1008#64 = some 0x6b02001f#32 := by
  simp only [aarch64_image]
  decide

/-- The bytes `00 d0 82 1a` at `0x100C` are the word `0x1a82d000`. -/
theorem fetch_c : fetch memory 0x100C#64 = some 0x1a82d000#32 := by
  simp only [aarch64_image]
  decide

/-- The bytes `c0 03 5f d6` at `0x1010` are the word `0xd65f03c0`. -/
theorem fetch_10 : fetch memory 0x1010#64 = some 0xd65f03c0#32 := by
  simp only [aarch64_image]
  decide

/-- The bytes `e0 03 01 2a` at `0x1014` are the word `0x2a0103e0`. -/
theorem fetch_14 : fetch memory 0x1014#64 = some 0x2a0103e0#32 := by
  simp only [aarch64_image]
  decide

/-- The bytes `c0 03 5f d6` at `0x1018` are the word `0xd65f03c0`. -/
theorem fetch_18 : fetch memory 0x1018#64 = some 0xd65f03c0#32 := by
  simp only [aarch64_image]
  decide

/-- The memory holds the fixture's seven words at `base`: word `i` at `base + 4 * i`. -/
theorem loaded (i : Nat) (h : i < clampI32.words.length) :
    fetch memory (base + BitVec.ofNat 64 (4 * i)) = some clampI32.words[i] :=
  match i, h with
  | 0, _ => fetch_0
  | 1, _ => fetch_4
  | 2, _ => fetch_8
  | 3, _ => fetch_c
  | 4, _ => fetch_10
  | 5, _ => fetch_14
  | 6, _ => fetch_18

/-! ## A step at each of the seven addresses -/

/-- A step at `0x1000` in the fixture's memory executes `CMP W0, W1`. -/
theorem step_cmp_lo {m : MState} (held : m.memory = memory) (at_pc : m.core.pc = 0x1000#64) :
    m.step = (Instr.addSubShifted .w32 .sub true 31#5 0#5 1#5 .lsl 0#6).exec m :=
  MState.step_of_fetch_decode (by rw [held, at_pc]; exact fetch_0) decode_6b01001f
    (by rw [at_pc]; decide) nofun

/-- A step at `0x1004` in the fixture's memory executes `B.LT` with `imm19 = 4`. -/
theorem step_blt {m : MState} (held : m.memory = memory) (at_pc : m.core.pc = 0x1004#64) :
    m.step = (Instr.bCond 0b1011#4 4#19).exec m :=
  MState.step_of_fetch_decode (by rw [held, at_pc]; exact fetch_4) decode_5400008b
    (by rw [at_pc]; decide) nofun

/-- A step at `0x1008` in the fixture's memory executes `CMP W0, W2`. -/
theorem step_cmp_hi {m : MState} (held : m.memory = memory) (at_pc : m.core.pc = 0x1008#64) :
    m.step = (Instr.addSubShifted .w32 .sub true 31#5 0#5 2#5 .lsl 0#6).exec m :=
  MState.step_of_fetch_decode (by rw [held, at_pc]; exact fetch_8) decode_6b02001f
    (by rw [at_pc]; decide) nofun

/-- A step at `0x100C` in the fixture's memory executes `CSEL W0, W0, W2, LE`. -/
theorem step_csel {m : MState} (held : m.memory = memory) (at_pc : m.core.pc = 0x100C#64) :
    m.step = (Instr.condSelect .w32 .csel 0#5 0#5 2#5 0b1101#4).exec m :=
  MState.step_of_fetch_decode (by rw [held, at_pc]; exact fetch_c) decode_1a82d000
    (by rw [at_pc]; decide) nofun

/-- A step at `0x1010` in the fixture's memory executes `RET`. -/
theorem step_ret_hi {m : MState} (held : m.memory = memory) (at_pc : m.core.pc = 0x1010#64) :
    m.step = (Instr.ret 30#5).exec m :=
  MState.step_of_fetch_decode (by rw [held, at_pc]; exact fetch_10) decode_d65f03c0
    (by rw [at_pc]; decide) nofun

/-- A step at `0x1014` in the fixture's memory executes `MOV W0, W1`. -/
theorem step_mov {m : MState} (held : m.memory = memory) (at_pc : m.core.pc = 0x1014#64) :
    m.step = (Instr.logicalShifted .w32 .orr 0#5 31#5 1#5 .lsl 0#6).exec m :=
  MState.step_of_fetch_decode (by rw [held, at_pc]; exact fetch_14) decode_2a0103e0
    (by rw [at_pc]; decide) nofun

/-- A step at `0x1018` in the fixture's memory executes `RET`. -/
theorem step_ret_lo {m : MState} (held : m.memory = memory) (at_pc : m.core.pc = 0x1018#64) :
    m.step = (Instr.ret 30#5).exec m :=
  MState.step_of_fetch_decode (by rw [held, at_pc]; exact fetch_18) decode_d65f03c0
    (by rw [at_pc]; decide) nofun

/-! ## The first two steps, common to both ways -/

/-- From a state at `base` in the fixture's memory, the first step is `CMP W0, W1`, and the
state after it is in the same memory at `0x1004`. -/
theorem first_of_exec {s : State} (entered : s.pc = base) {m1 : MState}
    (cmp : (Instr.addSubShifted .w32 .sub true 31#5 0#5 1#5 .lsl 0#6).exec ⟨s, memory⟩ =
      .retired m1) :
    (⟨s, memory⟩ : MState).step = .retired m1 ∧ m1.memory = memory ∧
      m1.core.pc = 0x1004#64 := by
  refine ⟨(step_cmp_lo rfl entered).trans cmp, ?_⟩
  rw [Instr.exec_subs] at cmp
  cases cmp
  refine ⟨rfl, ?_⟩
  change s.pc + 4 = 0x1004#64
  rw [entered]
  rfl

/-! ## The run when the branch is taken: four executed instructions -/

/-- From a state at `base` in the fixture's memory, if the condition LT holds after the
CMP, the four steps are CMP, B.LT, MOV and RET, at `0x1000`, `0x1004`, `0x1014` and
`0x1018`. -/
theorem steps_taken_of_exec {s : State} (entered : s.pc = base) {m1 m2 m3 m4 : MState}
    (cmp : (Instr.addSubShifted .w32 .sub true 31#5 0#5 1#5 .lsl 0#6).exec ⟨s, memory⟩ =
      .retired m1)
    (taken : condHolds 0b1011#4 m1.core.nzcv = true)
    (blt : (Instr.bCond 0b1011#4 4#19).exec m1 = .retired m2)
    (mov : (Instr.logicalShifted .w32 .orr 0#5 31#5 1#5 .lsl 0#6).exec m2 = .retired m3)
    (ret : (Instr.ret 30#5).exec m3 = .retired m4) :
    (⟨s, memory⟩ : MState).step = .retired m1 ∧ m1.core.pc = 0x1004#64 ∧
      m1.step = .retired m2 ∧ m2.core.pc = 0x1014#64 ∧
      m2.step = .retired m3 ∧ m3.core.pc = 0x1018#64 ∧ m3.step = .retired m4 := by
  obtain ⟨first, held1, at_4⟩ := first_of_exec entered cmp
  have second := (step_blt held1 at_4).trans blt
  have frame2 : m2.memory = memory ∧ m2.core.pc = 0x1014#64 := by
    rw [Instr.exec_bCond, ite_eq_left taken] at blt
    cases blt
    refine ⟨held1, ?_⟩
    change m1.core.pc + branchOffset 4#19 = 0x1014#64
    rw [at_4]
    decide
  have third := (step_mov frame2.1 frame2.2).trans mov
  have frame3 : m3.memory = memory ∧ m3.core.pc = 0x1018#64 := by
    rw [Instr.exec_mov] at mov
    cases mov
    refine ⟨frame2.1, ?_⟩
    change m2.core.pc + 4 = 0x1018#64
    rw [frame2.2]
    rfl
  exact ⟨first, at_4, second, frame2.2, third, frame3.2,
    (step_ret_lo frame3.1 frame3.2).trans ret⟩

/-- The run of four steps from `base`, when the branch is taken, is the four executed
instructions in sequence. -/
theorem run_taken_of_exec {s : State} (entered : s.pc = base) {m1 m2 m3 m4 : MState}
    (cmp : (Instr.addSubShifted .w32 .sub true 31#5 0#5 1#5 .lsl 0#6).exec ⟨s, memory⟩ =
      .retired m1)
    (taken : condHolds 0b1011#4 m1.core.nzcv = true)
    (blt : (Instr.bCond 0b1011#4 4#19).exec m1 = .retired m2)
    (mov : (Instr.logicalShifted .w32 .orr 0#5 31#5 1#5 .lsl 0#6).exec m2 = .retired m3)
    (ret : (Instr.ret 30#5).exec m3 = .retired m4) :
    Execution.run MState.stepOpt 4 ⟨s, memory⟩ = some m4 := by
  obtain ⟨first, -, second, -, third, -, fourth⟩ :=
    steps_taken_of_exec entered cmp taken blt mov ret
  rw [run_succ_of_step first, run_succ_of_step second, run_succ_of_step third,
    run_succ_of_step fourth, Execution.run_zero]

/-- Before each of the four steps the PC is in the code: `0x1000`, `0x1004`, `0x1014`,
`0x1018`. -/
theorem inside_taken_of_exec {s : State} (entered : s.pc = base) {m1 m2 m3 m4 : MState}
    (cmp : (Instr.addSubShifted .w32 .sub true 31#5 0#5 1#5 .lsl 0#6).exec ⟨s, memory⟩ =
      .retired m1)
    (taken : condHolds 0b1011#4 m1.core.nzcv = true)
    (blt : (Instr.bCond 0b1011#4 4#19).exec m1 = .retired m2)
    (mov : (Instr.logicalShifted .w32 .orr 0#5 31#5 1#5 .lsl 0#6).exec m2 = .retired m3)
    (ret : (Instr.ret 30#5).exec m3 = .retired m4) :
    Execution.SafePrefixes MState.stepOpt (fun m => clampI32.Covers base m.core.pc) 4
      ⟨s, memory⟩ := by
  obtain ⟨first, at_4, second, at_14, third, at_18, fourth⟩ :=
    steps_taken_of_exec entered cmp taken blt mov ret
  refine .cons ?_ (MState.stepOpt_eq_some_iff.mpr first)
    (.cons ?_ (MState.stepOpt_eq_some_iff.mpr second)
      (.cons ?_ (MState.stepOpt_eq_some_iff.mpr third)
        (.cons ?_ (MState.stepOpt_eq_some_iff.mpr fourth) (.zero _ _ _))))
  · change clampI32.Covers base s.pc
    rw [entered]
    decide
  · rw [at_4]
    decide
  · rw [at_14]
    decide
  · rw [at_18]
    decide

/-! ## The run when the branch is not taken: five executed instructions -/

/-- From a state at `base` in the fixture's memory, if the condition LT does not hold after
the first CMP, the five steps are CMP, B.LT, CMP, CSEL and RET, at `0x1000`, `0x1004`,
`0x1008`, `0x100C` and `0x1010`. -/
theorem steps_notTaken_of_exec {s : State} (entered : s.pc = base) {m1 m2 m3 m4 m5 : MState}
    (cmpLo : (Instr.addSubShifted .w32 .sub true 31#5 0#5 1#5 .lsl 0#6).exec ⟨s, memory⟩ =
      .retired m1)
    (notTaken : condHolds 0b1011#4 m1.core.nzcv = false)
    (blt : (Instr.bCond 0b1011#4 4#19).exec m1 = .retired m2)
    (cmpHi : (Instr.addSubShifted .w32 .sub true 31#5 0#5 2#5 .lsl 0#6).exec m2 = .retired m3)
    (csel : (Instr.condSelect .w32 .csel 0#5 0#5 2#5 0b1101#4).exec m3 = .retired m4)
    (ret : (Instr.ret 30#5).exec m4 = .retired m5) :
    (⟨s, memory⟩ : MState).step = .retired m1 ∧ m1.core.pc = 0x1004#64 ∧
      m1.step = .retired m2 ∧ m2.core.pc = 0x1008#64 ∧
      m2.step = .retired m3 ∧ m3.core.pc = 0x100C#64 ∧
      m3.step = .retired m4 ∧ m4.core.pc = 0x1010#64 ∧ m4.step = .retired m5 := by
  obtain ⟨first, held1, at_4⟩ := first_of_exec entered cmpLo
  have second := (step_blt held1 at_4).trans blt
  have frame2 : m2.memory = memory ∧ m2.core.pc = 0x1008#64 := by
    rw [Instr.exec_bCond, ite_eq_right (by rw [notTaken]; decide)] at blt
    cases blt
    refine ⟨held1, ?_⟩
    change m1.core.pc + 4 = 0x1008#64
    rw [at_4]
    rfl
  have third := (step_cmp_hi frame2.1 frame2.2).trans cmpHi
  have frame3 : m3.memory = memory ∧ m3.core.pc = 0x100C#64 := by
    rw [Instr.exec_subs] at cmpHi
    cases cmpHi
    refine ⟨frame2.1, ?_⟩
    change m2.core.pc + 4 = 0x100C#64
    rw [frame2.2]
    rfl
  have fourth := (step_csel frame3.1 frame3.2).trans csel
  have frame4 : m4.memory = memory ∧ m4.core.pc = 0x1010#64 := by
    rw [Instr.exec_csel] at csel
    cases csel
    refine ⟨frame3.1, ?_⟩
    change m3.core.pc + 4 = 0x1010#64
    rw [frame3.2]
    rfl
  exact ⟨first, at_4, second, frame2.2, third, frame3.2, fourth, frame4.2,
    (step_ret_hi frame4.1 frame4.2).trans ret⟩

/-- The run of five steps from `base`, when the branch is not taken, is the five executed
instructions in sequence. -/
theorem run_notTaken_of_exec {s : State} (entered : s.pc = base) {m1 m2 m3 m4 m5 : MState}
    (cmpLo : (Instr.addSubShifted .w32 .sub true 31#5 0#5 1#5 .lsl 0#6).exec ⟨s, memory⟩ =
      .retired m1)
    (notTaken : condHolds 0b1011#4 m1.core.nzcv = false)
    (blt : (Instr.bCond 0b1011#4 4#19).exec m1 = .retired m2)
    (cmpHi : (Instr.addSubShifted .w32 .sub true 31#5 0#5 2#5 .lsl 0#6).exec m2 = .retired m3)
    (csel : (Instr.condSelect .w32 .csel 0#5 0#5 2#5 0b1101#4).exec m3 = .retired m4)
    (ret : (Instr.ret 30#5).exec m4 = .retired m5) :
    Execution.run MState.stepOpt 5 ⟨s, memory⟩ = some m5 := by
  obtain ⟨first, -, second, -, third, -, fourth, -, fifth⟩ :=
    steps_notTaken_of_exec entered cmpLo notTaken blt cmpHi csel ret
  rw [run_succ_of_step first, run_succ_of_step second, run_succ_of_step third,
    run_succ_of_step fourth, run_succ_of_step fifth, Execution.run_zero]

/-- Before each of the five steps the PC is in the code: `0x1000`, `0x1004`, `0x1008`,
`0x100C`, `0x1010`. -/
theorem inside_notTaken_of_exec {s : State} (entered : s.pc = base)
    {m1 m2 m3 m4 m5 : MState}
    (cmpLo : (Instr.addSubShifted .w32 .sub true 31#5 0#5 1#5 .lsl 0#6).exec ⟨s, memory⟩ =
      .retired m1)
    (notTaken : condHolds 0b1011#4 m1.core.nzcv = false)
    (blt : (Instr.bCond 0b1011#4 4#19).exec m1 = .retired m2)
    (cmpHi : (Instr.addSubShifted .w32 .sub true 31#5 0#5 2#5 .lsl 0#6).exec m2 = .retired m3)
    (csel : (Instr.condSelect .w32 .csel 0#5 0#5 2#5 0b1101#4).exec m3 = .retired m4)
    (ret : (Instr.ret 30#5).exec m4 = .retired m5) :
    Execution.SafePrefixes MState.stepOpt (fun m => clampI32.Covers base m.core.pc) 5
      ⟨s, memory⟩ := by
  obtain ⟨first, at_4, second, at_8, third, at_c, fourth, at_10, fifth⟩ :=
    steps_notTaken_of_exec entered cmpLo notTaken blt cmpHi csel ret
  refine .cons ?_ (MState.stepOpt_eq_some_iff.mpr first)
    (.cons ?_ (MState.stepOpt_eq_some_iff.mpr second)
      (.cons ?_ (MState.stepOpt_eq_some_iff.mpr third)
        (.cons ?_ (MState.stepOpt_eq_some_iff.mpr fourth)
          (.cons ?_ (MState.stepOpt_eq_some_iff.mpr fifth) (.zero _ _ _)))))
  · change clampI32.Covers base s.pc
    rw [entered]
    decide
  · rw [at_4]
    decide
  · rw [at_8]
    decide
  · rw [at_c]
    decide
  · rw [at_10]
    decide

/-! ## The executed instructions compute the specification -/

/-- The condition LT on the flags of `CMP W0, W1` is the first comparison of the C source:
`x < lo` as signed numbers (`condHolds_lt_subs`). -/
theorem lt_eq_below (s : State) :
    condHolds 0b1011#4 (addWithCarry (s.readX .w32 0#5) (~~~(s.readX .w32 1#5)) true).2 =
      below s :=
  condHolds_lt_subs _ _

/-- When `x < lo`, the specification is `lo`: the value that MOV writes. -/
theorem spec_of_below (x lo hi : BitVec 32) (lt : x.slt lo = true) :
    clampI32Spec x lo hi = lo := by
  rw [clampI32Spec, ite_eq_left lt]

/-- What CSEL selects after `CMP W0, W2` is the specification when `x < lo` is false: `x`
when `x ≤ hi` as signed numbers, and `hi` when not. -/
theorem select_eq_spec (x lo hi : BitVec 32) (ge : x.slt lo = false) :
    (if condHolds 0b1101#4 (addWithCarry x (~~~hi) true).2 then x else hi) =
      clampI32Spec x lo hi := by
  rw [condHolds_le_subs, clampI32Spec, ge, BitVec.slt]
  by_cases h : x.toInt ≤ hi.toInt
  · simp [h, Int.not_lt.mpr h]
  · simp [h, Int.not_le.mp h]

/-- The way taken: a flag write and two PC writes, then a 32-bit write to X0 and two more PC
writes. The value stays in X0, the flags stay, and the last PC stays. -/
theorem collapse_taken (s : State) (v : BitVec 32) (f : NZCV) (p p' p'' q : BitVec 64) :
    (((((s.setNZCV f).setPC p).setPC p').writeX .w32 0#5 v).setPC p'').setPC q =
      ((s.writeX .w32 0#5 v).setNZCV f).setPC q := by
  simp [State.writeX_of_ne _ _ (show (0#5 : Reg) ≠ 31#5 by decide), State.setNZCV, State.setPC]

/-- The way not taken: two flag writes with PC writes between and after them, then a 32-bit
write to X0 and two more PC writes. The value stays in X0, the second flags stay, and the
last PC stays. -/
theorem collapse_notTaken (s : State) (v : BitVec 32) (f f' : NZCV)
    (p p' p'' p''' q : BitVec 64) :
    (((((((s.setNZCV f).setPC p).setPC p').setNZCV f').setPC p'').writeX .w32 0#5 v).setPC
        p''').setPC q =
      ((s.writeX .w32 0#5 v).setNZCV f').setPC q := by
  simp [State.writeX_of_ne _ _ (show (0#5 : Reg) ≠ 31#5 by decide), State.setNZCV, State.setPC]

/-- When `x < lo`, the condition LT holds after `CMP W0, W1`, and the four instructions of
the way taken, executed in sequence from any state and with any memory, give `final`. -/
theorem exec_taken (s : State) (mem : Memory) (lt : below s = true) :
    ∃ m1 m2 m3,
      (Instr.addSubShifted .w32 .sub true 31#5 0#5 1#5 .lsl 0#6).exec ⟨s, mem⟩ = .retired m1 ∧
      condHolds 0b1011#4 m1.core.nzcv = true ∧
      (Instr.bCond 0b1011#4 4#19).exec m1 = .retired m2 ∧
      (Instr.logicalShifted .w32 .orr 0#5 31#5 1#5 .lsl 0#6).exec m2 = .retired m3 ∧
      (Instr.ret 30#5).exec m3 = .retired ⟨final s, mem⟩ := by
  refine ⟨_, _, _, Instr.exec_subs .., ?_, Instr.exec_bCond .., Instr.exec_mov .., ?_⟩
  · simp only [show (0#6).toNat = 0 from rfl, shiftReg_lsl_zero, State.setPC_nzcv,
      State.setNZCV_nzcv]
    exact (lt_eq_below s).trans lt
  · rw [Instr.exec_ret]
    refine congrArg (fun core => Outcome.retired ⟨core, mem⟩) ?_
    simp only [show (0#6).toNat = 0 from rfl, shiftReg_lsl_zero, State.writeX_zr,
      State.readX_setPC, State.readX_setNZCV,
      State.readX_writeX_other _ (show (30#5 : Reg) ≠ 0#5 by decide), collapse_taken, final,
      lt, ite_true, spec_of_below _ _ _ lt]

/-- When `x < lo` is false, the condition LT does not hold after `CMP W0, W1`, and the five
instructions of the way not taken, executed in sequence from any state and with any memory,
give `final`. -/
theorem exec_notTaken (s : State) (mem : Memory) (ge : below s = false) :
    ∃ m1 m2 m3 m4,
      (Instr.addSubShifted .w32 .sub true 31#5 0#5 1#5 .lsl 0#6).exec ⟨s, mem⟩ = .retired m1 ∧
      condHolds 0b1011#4 m1.core.nzcv = false ∧
      (Instr.bCond 0b1011#4 4#19).exec m1 = .retired m2 ∧
      (Instr.addSubShifted .w32 .sub true 31#5 0#5 2#5 .lsl 0#6).exec m2 = .retired m3 ∧
      (Instr.condSelect .w32 .csel 0#5 0#5 2#5 0b1101#4).exec m3 = .retired m4 ∧
      (Instr.ret 30#5).exec m4 = .retired ⟨final s, mem⟩ := by
  refine ⟨_, _, _, _, Instr.exec_subs .., ?_, Instr.exec_bCond .., Instr.exec_subs ..,
    Instr.exec_csel .., ?_⟩
  · simp only [show (0#6).toNat = 0 from rfl, shiftReg_lsl_zero, State.setPC_nzcv,
      State.setNZCV_nzcv]
    exact (lt_eq_below s).trans ge
  · rw [Instr.exec_ret]
    refine congrArg (fun core => Outcome.retired ⟨core, mem⟩) ?_
    simp only [show (0#6).toNat = 0 from rfl, shiftReg_lsl_zero, State.writeX_zr,
      State.readX_setPC, State.readX_setNZCV, State.setPC_nzcv, State.setNZCV_nzcv,
      State.readX_writeX_other _ (show (30#5 : Reg) ≠ 0#5 by decide), collapse_notTaken,
      final, ge, Bool.false_eq_true, ite_false, select_eq_spec _ _ _ ge]

/-! ## Entry to RET -/

/-- When `x < lo`: from any state at `base`, four steps give `final`. -/
theorem run_eq_below (s : State) (entered : s.pc = base) (lt : below s = true) :
    Execution.run MState.stepOpt 4 ⟨s, memory⟩ = some ⟨final s, memory⟩ := by
  obtain ⟨m1, m2, m3, cmp, taken, blt, mov, ret⟩ := exec_taken s memory lt
  exact run_taken_of_exec entered cmp taken blt mov ret

/-- When `x < lo` is false: from any state at `base`, five steps give `final`. -/
theorem run_eq_notBelow (s : State) (entered : s.pc = base) (ge : below s = false) :
    Execution.run MState.stepOpt 5 ⟨s, memory⟩ = some ⟨final s, memory⟩ := by
  obtain ⟨m1, m2, m3, m4, cmpLo, notTaken, blt, cmpHi, csel, ret⟩ := exec_notTaken s memory ge
  exact run_notTaken_of_exec entered cmpLo notTaken blt cmpHi csel ret

/-- When `x < lo`: from any state at `base` whose X30 is not an address of the code, the
fixture returns after four instructions in `final`. -/
theorem returns_below (s : State) (entered : s.pc = base)
    (outside : ¬ clampI32.Covers base (s.readX .w64 30#5)) (lt : below s = true) :
    clampI32.Returns base 4 ⟨s, memory⟩ ⟨final s, memory⟩ := by
  obtain ⟨m1, m2, m3, cmp, taken, blt, mov, ret⟩ := exec_taken s memory lt
  exact
    { entered := entered
      loaded := loaded
      ran := run_taken_of_exec entered cmp taken blt mov ret
      inside := inside_taken_of_exec entered cmp taken blt mov ret
      returned := rfl
      outside := outside }

/-- When `x < lo` is false: from any state at `base` whose X30 is not an address of the
code, the fixture returns after five instructions in `final`. -/
theorem returns_notBelow (s : State) (entered : s.pc = base)
    (outside : ¬ clampI32.Covers base (s.readX .w64 30#5)) (ge : below s = false) :
    clampI32.Returns base 5 ⟨s, memory⟩ ⟨final s, memory⟩ := by
  obtain ⟨m1, m2, m3, m4, cmpLo, notTaken, blt, cmpHi, csel, ret⟩ := exec_notTaken s memory ge
  exact
    { entered := entered
      loaded := loaded
      ran := run_notTaken_of_exec entered cmpLo notTaken blt cmpHi csel ret
      inside := inside_notTaken_of_exec entered cmpLo notTaken blt cmpHi csel ret
      returned := rfl
      outside := outside }

/-- The number of steps when `x < lo`. -/
theorem steps_of_below {s : State} (lt : below s = true) : steps s = 4 := by
  rw [steps, ite_eq_left lt]

/-- The number of steps when `x < lo` is false. -/
theorem steps_of_notBelow {s : State} (ge : below s = false) : steps s = 5 := by
  rw [steps, ite_eq_right (by rw [ge]; decide)]

/-- From any state at `base`, `steps s` steps give `final`. -/
theorem run_eq (s : State) (entered : s.pc = base) :
    Execution.run MState.stepOpt (steps s) ⟨s, memory⟩ = some ⟨final s, memory⟩ := by
  cases h : below s
  · rw [steps_of_notBelow h]
    exact run_eq_notBelow s entered h
  · rw [steps_of_below h]
    exact run_eq_below s entered h

/-- From any state at `base` whose X30 is not an address of the code, the fixture returns
after `steps s` instructions in `final`. -/
theorem returns (s : State) (entered : s.pc = base)
    (outside : ¬ clampI32.Covers base (s.readX .w64 30#5)) :
    clampI32.Returns base (steps s) ⟨s, memory⟩ ⟨final s, memory⟩ := by
  cases h : below s
  · rw [steps_of_notBelow h]
    exact returns_notBelow s entered outside h
  · rw [steps_of_below h]
    exact returns_below s entered outside h

/-! ## The specification on integers, and the step after the return -/

/-- `clampI32Spec` on integers: the C text, with the three arguments read as signed
numbers. -/
theorem spec_toInt (x lo hi : BitVec 32) :
    (clampI32Spec x lo hi).toInt =
      if x.toInt < lo.toInt then lo.toInt else if hi.toInt < x.toInt then hi.toInt
        else x.toInt := by
  simp only [clampI32Spec, BitVec.slt, decide_eq_true_eq]
  split
  · rfl
  · split <;> rfl

/-- A step at `returnAddress` in the fixture's memory is a fetch fault: no region is there. -/
theorem step_at_return (s : State) (at_return : s.pc = returnAddress) :
    (⟨s, memory⟩ : MState).step = .fetchFault :=
  MState.step_fetchFault_of_not_executable (m := ⟨s, memory⟩) (by
    change ¬ memory.Permitted .execute s.pc.toNat 4
    rw [at_return]
    decide)

end Silmaril.Proofs.Machine.AArch64.Fixtures.ClampI32
