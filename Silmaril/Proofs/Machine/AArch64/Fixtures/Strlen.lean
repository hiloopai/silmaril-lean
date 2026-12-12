module

public import Silmaril.Machine.AArch64.Fixtures.Defs
public import Silmaril.Machine.AArch64.Step.Thms
public import Silmaril.Machine.AArch64.Decode.Thms
public import Silmaril.Machine.AArch64.State.Thms

/-!
# AArch64 fixture `strlen`: proofs

Proofs for `Silmaril.Machine.AArch64.Fixtures.Thms`.

`strlen` has a loop, so the number of instructions from its entry to its RET is not fixed:
it is 4 for the empty string and `2 * n + 5` for a string of `n ≥ 1` characters. With the
code at `0x1000`:

* **empty string**: `LDRB W1, [X0]` at `0x1000`, `CBZ W1` at `0x1004` (taken),
  `MOVZ X0, #0` at `0x101c`, `RET` at `0x1020`.
* **`n ≥ 1` characters**: `LDRB W1, [X0]` at `0x1000`, `CBZ W1` at `0x1004` (not taken),
  `MOV X1, X0` at `0x1008`; then `n` times `LDRB W2, [X1, #1]!` at `0x100c` and `CBNZ W2`
  at `0x1010`, taken `n - 1` times; then `SUB X0, X1, X0` at `0x1014` and `RET` at
  `0x1018`.

Method. The memory is a variable: every statement up to `returns` is for any memory `mem`
that holds the nine words at `0x1000` (the hypothesis `loaded`), and the bytes of the
string are hypotheses on `loadByte mem`.

* **Chaining.** `Runs k a b`: `k` steps from `a` retire and give `b`, and before each of
  them the PC is in the code. `Runs.zero`, `Runs.cons` (one retired step in front) and
  `Runs.trans` (one run after another) build a run from steps.
* **One step at each address.** `step_0` to `step_20`: a step at each of the nine addresses
  retires in the state that the instruction's equation of
  `Silmaril.Machine.AArch64.Step.Thms` gives. The two loads take the loaded byte as a
  hypothesis; `step_0_fault` and `step_c_fault` are the steps when the load fails. The two
  branches have one lemma for each direction: `step_4_taken`, `step_4_not`,
  `step_10_taken`, `step_10_not`.
* **The loop.** `pass_again`: two steps from `0x100c` back to `0x100c`, when the byte
  loaded is not zero. `pass_last`: two steps from `0x100c` to `0x1014`, when it is zero.
  `loop`: by induction on the number of passes left, the passes from X1 = `x0 + k` reach
  `0x1014` with X1 = `x0 + n` and X2 = 0. The state after the loop is written `loopEnd`;
  `loopEnd_pass` says that the writes of an earlier pass are overwritten.
* **Register states.** `state_ext_readX`: two register states are equal if every register
  read at 64 bits, SP, the PC and the flags are equal. It brings the state that the steps
  give to the form of `Strlen.final`.
* **Entry to RET.** `runs_empty` and `runs_nonempty` chain the steps before the loop, the
  loop and the steps after it. `returns` splits on `n = 0`; `returns_string` is `returns`
  with the string given as a list of bytes.
* **No terminator.** `loop_fault` is `loop` when the byte at `x0 + n` does not load;
  `faults_runs` and `faults` give the run of `2 * n + 1` steps and the `dataFault` after
  it.
* **Rows.** `loaded` reads the nine words from the image of `Strlen.memory`. Each row is
  `returns_string` at that memory, with its hypotheses checked by the recipe of
  `Silmaril.Machine.AArch64.Memory.Image.Thms`, and then `decide` on the observation of
  `Strlen.final`. `run_unterminated` is `faults` with `n = 3`, `run_unterminated_faults`
  chains `runs_head`, two `pass_again` and `step_c_fault` at that memory, and
  `step_unmapped` is `faults_at_entry`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Fixtures.Strlen

open Silmaril.Machine
open Silmaril.Machine.AArch64
open Silmaril.Machine.AArch64.Strlen
open Silmaril.Process (Memory)

/-! ## Chaining: a run whose program counters stay in the code -/

/-- `k` steps from `a` retire and give `b`, and before each of them the PC is an address of
the code of `strlen` placed at `base`. These are the fields `ran` and `inside` of
`Fixture.Returns`. -/
def Runs (k : Nat) (a b : MState) : Prop :=
  Execution.run MState.stepOpt k a = some b ∧
    Execution.SafePrefixes MState.stepOpt (fun m => strlen.Covers base m.core.pc) k a

/-- No step: the run of zero steps from `a` gives `a`. -/
theorem Runs.zero (a : MState) : Runs 0 a a := ⟨rfl, .zero _ _ _⟩

/-- One retired step in front of a run: if the PC of `a` is in the code and a step from `a`
retires in `b`, a run of `k` steps from `b` is a run of `k + 1` steps from `a`. -/
theorem Runs.cons {k : Nat} {a b c : MState} (inside : strlen.Covers base a.core.pc)
    (step : a.step = .retired b) (rest : Runs k b c) : Runs (k + 1) a c := by
  have opt := MState.stepOpt_eq_some_iff.mpr step
  exact ⟨by rw [Execution.run_succ, opt, Option.bind_some]; exact rest.1,
    .cons inside opt rest.2⟩

/-- One run after another: `j` steps from `a` to `b` and `k` steps from `b` to `c` are
`j + k` steps from `a` to `c`. -/
theorem Runs.trans {j k : Nat} {a b c : MState} (first : Runs j a b) (second : Runs k b c) :
    Runs (j + k) a c :=
  ⟨by rw [Execution.run_add, first.1]; exact second.1, .append first.2 first.1 second.2⟩

/-! ## Register states are equal when all their observations are -/

/-- Two register states are equal if every register read at 64 bits, SP, the PC and the
flags are equal. A register state holds a function from the 31 register numbers, and a
64-bit read of register `i` below 31 is the value of that function at `i`. -/
theorem state_ext_readX {s t : State} (regs : ∀ r : Reg, s.readX .w64 r = t.readX .w64 r)
    (sp : s.sp = t.sp) (pc : s.pc = t.pc) (nzcv : s.nzcv = t.nzcv) : s = t := by
  obtain ⟨sr, ssp, spc, sf⟩ := s
  obtain ⟨tr, tsp, tpc, tf⟩ := t
  simp only at sp pc nzcv
  subst sp pc nzcv
  have : sr = tr := by
    funext i
    have lt : i.val < 31 := i.isLt
    have ne : BitVec.ofNat 5 i.val ≠ 31#5 := by
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      omega
    have h := regs (BitVec.ofNat 5 i.val)
    rw [State.readX_of_ne _ _ ne, State.readX_of_ne _ _ ne] at h
    have idx : Reg.index (BitVec.ofNat 5 i.val) ne = i := by
      apply Fin.ext
      simp only [Reg.index, BitVec.toNat_ofNat]
      omega
    simpa [idx] using h
  subst this
  rfl

/-! ## One step at each of the nine addresses, for any memory that holds the words -/

section Steps

variable {mem : Memory}
  (loaded : ∀ (i : Nat) (h : i < strlen.words.length),
    fetch mem (base + BitVec.ofNat 64 (4 * i)) = some strlen.words[i])

include loaded

/-- A step at `0x1000`, `LDRB W1, [X0]`, when the byte at X0 loads: W1 gets the byte
zero-extended, and the PC is at `0x1004`. -/
theorem step_0 {s : State} (at_pc : s.pc = 0x1000#64) {byte : BitVec 8}
    (ld : loadByte mem (s.readX .w64 0#5) = some byte) :
    (⟨s, mem⟩ : MState).step =
      .retired ⟨(s.writeX .w32 1#5 (byte.setWidth 32)).setPC 0x1004#64, mem⟩ := by
  have ld' : loadByte (⟨s, mem⟩ : MState).memory ((⟨s, mem⟩ : MState).core.readXSP .w64 0#5 +
      (0#12 : BitVec 12).setWidth 64) = some byte := by
    simpa using ld
  rw [MState.step_of_fetch_decode (by rw [at_pc]; exact loaded 0 (by decide)) decode_39400001
    (by rw [at_pc]; decide) nofun, Instr.exec_ldrb_offset_of_load _ ld']
  simp only [at_pc]
  rfl

/-- A step at `0x1000`, `LDRB W1, [X0]`, when the byte at X0 does not load: `dataFault`. -/
theorem step_0_fault {s : State} (at_pc : s.pc = 0x1000#64)
    (ld : loadByte mem (s.readX .w64 0#5) = none) :
    (⟨s, mem⟩ : MState).step = .dataFault := by
  have ld' : loadByte (⟨s, mem⟩ : MState).memory ((⟨s, mem⟩ : MState).core.readXSP .w64 0#5 +
      (0#12 : BitVec 12).setWidth 64) = none := by
    simpa using ld
  rw [MState.step_of_fetch_decode (by rw [at_pc]; exact loaded 0 (by decide)) decode_39400001
    (by rw [at_pc]; decide) nofun, Instr.exec_ldrb_offset_of_fault _ ld']

/-- A step at `0x1004`, `CBZ W1`, taken: W1 is zero, and the PC is at `0x101c`. -/
theorem step_4_taken {s : State} (at_pc : s.pc = 0x1004#64) (zero : s.readX .w32 1#5 = 0#32) :
    (⟨s, mem⟩ : MState).step = .retired ⟨s.setPC 0x101c#64, mem⟩ := by
  rw [MState.step_of_fetch_decode (by rw [at_pc]; exact loaded 1 (by decide)) decode_340000c1
    (by rw [at_pc]; decide) nofun, Instr.exec_cbz]
  simp only [at_pc, zero]
  rfl

/-- A step at `0x1004`, `CBZ W1`, not taken: W1 is not zero, and the PC is at `0x1008`. -/
theorem step_4_not {s : State} (at_pc : s.pc = 0x1004#64) (nonzero : s.readX .w32 1#5 ≠ 0#32) :
    (⟨s, mem⟩ : MState).step = .retired ⟨s.setPC 0x1008#64, mem⟩ := by
  rw [MState.step_of_fetch_decode (by rw [at_pc]; exact loaded 1 (by decide)) decode_340000c1
    (by rw [at_pc]; decide) nofun, Instr.exec_cbz, ite_eq_right (by simpa using nonzero)]
  simp only [at_pc]
  rfl

/-- A step at `0x1008`, `MOV X1, X0`: X1 gets X0, and the PC is at `0x100c`. -/
theorem step_8 {s : State} (at_pc : s.pc = 0x1008#64) :
    (⟨s, mem⟩ : MState).step =
      .retired ⟨(s.writeX .w64 1#5 (s.readX .w64 0#5)).setPC 0x100c#64, mem⟩ := by
  rw [MState.step_of_fetch_decode (by rw [at_pc]; exact loaded 2 (by decide)) decode_aa0003e1
    (by rw [at_pc]; decide) nofun, Instr.exec_mov]
  simp only [at_pc]
  rfl

/-- A step at `0x100c`, `LDRB W2, [X1, #1]!`, when the byte at X1 + 1 loads: W2 gets the
byte zero-extended, X1 gets X1 + 1, and the PC is at `0x1010`. -/
theorem step_c {s : State} (at_pc : s.pc = 0x100c#64) {byte : BitVec 8}
    (ld : loadByte mem (s.readX .w64 1#5 + 1#64) = some byte) :
    (⟨s, mem⟩ : MState).step = .retired ⟨((s.writeX .w32 2#5 (byte.setWidth 32)).writeX .w64 1#5
      (s.readX .w64 1#5 + 1#64)).setPC 0x1010#64, mem⟩ := by
  have ld' : loadByte (⟨s, mem⟩ : MState).memory ((⟨s, mem⟩ : MState).core.readXSP .w64 1#5 +
      (1#9 : BitVec 9).signExtend 64) = some byte := by
    simpa using ld
  rw [MState.step_of_fetch_decode (by rw [at_pc]; exact loaded 3 (by decide)) decode_38401c22
    (by rw [at_pc]; decide) nofun, Instr.exec_ldrb_pre_of_load _ ld']
  simp only [at_pc]
  rfl

/-- A step at `0x100c`, `LDRB W2, [X1, #1]!`, when the byte at X1 + 1 does not load:
`dataFault`. -/
theorem step_c_fault {s : State} (at_pc : s.pc = 0x100c#64)
    (ld : loadByte mem (s.readX .w64 1#5 + 1#64) = none) :
    (⟨s, mem⟩ : MState).step = .dataFault := by
  have ld' : loadByte (⟨s, mem⟩ : MState).memory ((⟨s, mem⟩ : MState).core.readXSP .w64 1#5 +
      (1#9 : BitVec 9).signExtend 64) = none := by
    simpa using ld
  rw [MState.step_of_fetch_decode (by rw [at_pc]; exact loaded 3 (by decide)) decode_38401c22
    (by rw [at_pc]; decide) nofun, Instr.exec_ldrb_pre_of_fault _ ld']

/-- A step at `0x1010`, `CBNZ W2`, taken: W2 is not zero, and the PC is back at `0x100c`. -/
theorem step_10_taken {s : State} (at_pc : s.pc = 0x1010#64)
    (nonzero : s.readX .w32 2#5 ≠ 0#32) :
    (⟨s, mem⟩ : MState).step = .retired ⟨s.setPC 0x100c#64, mem⟩ := by
  rw [MState.step_of_fetch_decode (by rw [at_pc]; exact loaded 4 (by decide)) decode_35ffffe2
    (by rw [at_pc]; decide) nofun, Instr.exec_cbnz, ite_eq_left (by simpa using nonzero)]
  simp only [at_pc]
  rfl

/-- A step at `0x1010`, `CBNZ W2`, not taken: W2 is zero, and the PC is at `0x1014`. -/
theorem step_10_not {s : State} (at_pc : s.pc = 0x1010#64) (zero : s.readX .w32 2#5 = 0#32) :
    (⟨s, mem⟩ : MState).step = .retired ⟨s.setPC 0x1014#64, mem⟩ := by
  rw [MState.step_of_fetch_decode (by rw [at_pc]; exact loaded 4 (by decide)) decode_35ffffe2
    (by rw [at_pc]; decide) nofun, Instr.exec_cbnz]
  simp only [at_pc, zero]
  rfl

/-- A step at `0x1014`, `SUB X0, X1, X0`: X0 gets X1 − X0 on 64 bits, and the PC is at
`0x1018`. -/
theorem step_14 {s : State} (at_pc : s.pc = 0x1014#64) :
    (⟨s, mem⟩ : MState).step = .retired
      ⟨(s.writeX .w64 0#5 (s.readX .w64 1#5 - s.readX .w64 0#5)).setPC 0x1018#64, mem⟩ := by
  rw [MState.step_of_fetch_decode (by rw [at_pc]; exact loaded 5 (by decide)) decode_cb000020
    (by rw [at_pc]; decide) nofun, Instr.exec_sub_eq]
  simp only [at_pc, show (0#6).toNat = 0 from rfl, shiftReg_lsl_zero]
  rfl

/-- A step at `0x1018`, `RET`: the PC is the value of X30. -/
theorem step_18 {s : State} (at_pc : s.pc = 0x1018#64) :
    (⟨s, mem⟩ : MState).step = .retired ⟨s.setPC (s.readX .w64 30#5), mem⟩ := by
  rw [MState.step_of_fetch_decode (by rw [at_pc]; exact loaded 6 (by decide)) decode_d65f03c0
    (by rw [at_pc]; decide) nofun, Instr.exec_ret]

/-- A step at `0x101c`, `MOVZ X0, #0`: X0 gets 0, and the PC is at `0x1020`. -/
theorem step_1c {s : State} (at_pc : s.pc = 0x101c#64) :
    (⟨s, mem⟩ : MState).step = .retired ⟨(s.writeX .w64 0#5 0#64).setPC 0x1020#64, mem⟩ := by
  rw [MState.step_of_fetch_decode (by rw [at_pc]; exact loaded 7 (by decide)) decode_d2800000
    (by rw [at_pc]; decide) nofun, Instr.exec_movz]
  simp only [at_pc]
  rfl

/-- A step at `0x1020`, `RET`: the PC is the value of X30. -/
theorem step_20 {s : State} (at_pc : s.pc = 0x1020#64) :
    (⟨s, mem⟩ : MState).step = .retired ⟨s.setPC (s.readX .w64 30#5), mem⟩ := by
  rw [MState.step_of_fetch_decode (by rw [at_pc]; exact loaded 8 (by decide)) decode_d65f03c0
    (by rw [at_pc]; decide) nofun, Instr.exec_ret]

end Steps

/-! ## The loop -/

/-- A byte that is not zero, zero-extended to 32 bits, is not zero. So the CBZ and the CBNZ,
which test W1 and W2, test the byte that was loaded. -/
theorem setWidth_32_ne_zero {b : BitVec 8} (h : b ≠ 0#8) : b.setWidth 32 ≠ 0#32 := by
  revert b
  decide

/-- The register state when the loop is left, from the state `s` at any entry of the loop:
X2 = 0 (the terminator, a 32-bit write), X1 = `x1` (its address), PC = `0x1014`; everything
else as in `s`. -/
def loopEnd (s : State) (x1 : BitVec 64) : State :=
  ((s.writeX .w32 2#5 0#32).writeX .w64 1#5 x1).setPC 0x1014#64

/-- Leaving the loop from a state that went round once more is leaving it from the state
before: the earlier writes to X2, to X1 and to the PC are overwritten. -/
theorem loopEnd_pass (s : State) (b : BitVec 32) (y x1 : BitVec 64) :
    loopEnd (((s.writeX .w32 2#5 b).writeX .w64 1#5 y).setPC 0x100c#64) x1 = loopEnd s x1 := by
  apply state_ext_readX
  · intro r
    by_cases h1 : r = 1#5
    · subst h1; simp [loopEnd]
    · by_cases h2 : r = 2#5
      · subst h2; simp [loopEnd]
      · simp [loopEnd, h1, h2]
  · simp [loopEnd]
  · rfl
  · simp [loopEnd]

section Loop

variable {mem : Memory}
  (loaded : ∀ (i : Nat) (h : i < strlen.words.length),
    fetch mem (base + BitVec.ofNat 64 (4 * i)) = some strlen.words[i])

include loaded

/-- One pass of the loop that goes round again: the byte at X1 + 1 loads and is not zero.
Two steps, from `0x100c` back to `0x100c`, with X1 advanced by one and the byte in W2. -/
theorem pass_again {s : State} (at_pc : s.pc = 0x100c#64) {byte : BitVec 8}
    (ld : loadByte mem (s.readX .w64 1#5 + 1#64) = some byte) (nonzero : byte ≠ 0#8) :
    Runs 2 ⟨s, mem⟩ ⟨((s.writeX .w32 2#5 (byte.setWidth 32)).writeX .w64 1#5
      (s.readX .w64 1#5 + 1#64)).setPC 0x100c#64, mem⟩ := by
  refine .cons ?_ (step_c loaded at_pc ld) (.cons ?_ (step_10_taken loaded rfl ?_) (.zero _))
  · change strlen.Covers base s.pc
    rw [at_pc]
    decide
  · change strlen.Covers base 0x1010#64
    decide
  · simpa using setWidth_32_ne_zero nonzero

/-- The last pass of the loop: the byte at X1 + 1 loads and is zero. Two steps, from
`0x100c` to `0x1014`. -/
theorem pass_last {s : State} (at_pc : s.pc = 0x100c#64)
    (ld : loadByte mem (s.readX .w64 1#5 + 1#64) = some 0#8) :
    Runs 2 ⟨s, mem⟩ ⟨loopEnd s (s.readX .w64 1#5 + 1#64), mem⟩ := by
  refine .cons ?_ (step_c loaded at_pc ld) (.cons ?_ (step_10_not loaded rfl ?_) (.zero _))
  · change strlen.Covers base s.pc
    rw [at_pc]
    decide
  · change strlen.Covers base 0x1010#64
    decide
  · simp

/-- **The loop.** From a state at `0x100c` whose X1 is `x0 + k`, where the bytes at
`x0 + k + 1`, …, `x0 + n - 1` load and are not zero and the byte at `x0 + n` loads as zero
(`k < n`): the run of `2 * (n - k)` steps reaches `0x1014` with X1 = `x0 + n` and X2 = 0,
everything else unchanged, and before each step the PC is in the code. It is stated with
the number `j = n - k` of passes left, and proved by induction on `j`. -/
theorem loop (x0 : BitVec 64) (n : Nat)
    (chars : ∀ i, 0 < i → i < n →
      ∃ byte, loadByte mem (x0 + BitVec.ofNat 64 i) = some byte ∧ byte ≠ 0#8)
    (terminator : loadByte mem (x0 + BitVec.ofNat 64 n) = some 0#8) :
    ∀ (j k : Nat), k + j = n → 0 < j → ∀ s : State, s.pc = 0x100c#64 →
      s.readX .w64 1#5 = x0 + BitVec.ofNat 64 k →
      Runs (2 * j) ⟨s, mem⟩ ⟨loopEnd s (x0 + BitVec.ofNat 64 n), mem⟩ := by
  intro j
  induction j with
  | zero => intro k _ h; omega
  | succ j ih =>
    intro k sum _ s at_pc x1
    have addr : s.readX .w64 1#5 + 1#64 = x0 + BitVec.ofNat 64 (k + 1) := by
      rw [x1, BitVec.add_assoc, BitVec.ofNat_add]
    by_cases last : j = 0
    · subst last
      have kn : k + 1 = n := by omega
      rw [← kn, ← addr]
      exact pass_last loaded at_pc (by rw [addr, kn]; exact terminator)
    · obtain ⟨byte, ld, nonzero⟩ := chars (k + 1) (by omega) (by omega)
      have first := pass_again loaded at_pc (by rw [addr]; exact ld) nonzero
      have rest := ih (k + 1) (by omega) (by omega)
        (((s.writeX .w32 2#5 (byte.setWidth 32)).writeX .w64 1#5
          (s.readX .w64 1#5 + 1#64)).setPC 0x100c#64) rfl (by simp [addr])
      rw [loopEnd_pass] at rest
      have both := first.trans rest
      rwa [show 2 + 2 * j = 2 * (j + 1) by omega] at both

/-- The loop when the byte at `x0 + n` cannot be loaded: after `2 * (n - k - 1)` steps in
the code, the next step, the load at `0x100c`, is a `dataFault`. As `loop`, with `j` the
number of passes left. -/
theorem loop_fault (x0 : BitVec 64) (n : Nat)
    (chars : ∀ i, 0 < i → i < n →
      ∃ byte, loadByte mem (x0 + BitVec.ofNat 64 i) = some byte ∧ byte ≠ 0#8)
    (unreadable : loadByte mem (x0 + BitVec.ofNat 64 n) = none) :
    ∀ (j k : Nat), k + j = n → 0 < j → ∀ s : State, s.pc = 0x100c#64 →
      s.readX .w64 1#5 = x0 + BitVec.ofNat 64 k →
      ∃ t, Runs (2 * (j - 1)) ⟨s, mem⟩ t ∧ t.step = .dataFault := by
  intro j
  induction j with
  | zero => intro k _ h; omega
  | succ j ih =>
    intro k sum _ s at_pc x1
    have addr : s.readX .w64 1#5 + 1#64 = x0 + BitVec.ofNat 64 (k + 1) := by
      rw [x1, BitVec.add_assoc, BitVec.ofNat_add]
    by_cases last : j = 0
    · subst last
      exact ⟨_, .zero _, step_c_fault loaded at_pc
        (by rw [addr, show k + 1 = n by omega]; exact unreadable)⟩
    · obtain ⟨byte, ld, nonzero⟩ := chars (k + 1) (by omega) (by omega)
      have first := pass_again loaded at_pc (by rw [addr]; exact ld) nonzero
      obtain ⟨t, rest, fault⟩ := ih (k + 1) (by omega) (by omega)
        (((s.writeX .w32 2#5 (byte.setWidth 32)).writeX .w64 1#5
          (s.readX .w64 1#5 + 1#64)).setPC 0x100c#64) rfl (by simp [addr])
      refine ⟨t, ?_, fault⟩
      have both := first.trans rest
      rwa [show 2 + 2 * (j - 1) = 2 * (j + 1 - 1) by omega] at both

end Loop

/-! ## Entry to RET, for every memory and every string -/

section Returns

variable {mem : Memory}
  (loaded : ∀ (i : Nat) (h : i < strlen.words.length),
    fetch mem (base + BitVec.ofNat 64 (4 * i)) = some strlen.words[i])

include loaded

/-- The three steps before the loop, for a string whose first byte `b0` is not zero: LDRB,
CBZ (not taken) and MOV, from the entry to `0x100c`, with the byte in W1 and X1 = X0. -/
theorem runs_head (s : State) (entered : s.pc = base) {b0 : BitVec 8}
    (ld0 : loadByte mem (s.readX .w64 0#5) = some b0) (nz0 : b0 ≠ 0#8) :
    Runs 3 ⟨s, mem⟩ ⟨((((s.writeX .w32 1#5 (b0.setWidth 32)).setPC 0x1004#64).setPC
      0x1008#64).writeX .w64 1#5 ((((s.writeX .w32 1#5 (b0.setWidth 32)).setPC
        0x1004#64).setPC 0x1008#64).readX .w64 0#5)).setPC 0x100c#64, mem⟩ := by
  refine .cons ?_ (step_0 loaded entered ld0)
    (.cons ?_ (step_4_not loaded rfl ?_) (.cons ?_ (step_8 loaded rfl) (.zero _)))
  · change strlen.Covers base s.pc
    rw [entered]
    decide
  · change strlen.Covers base 0x1004#64
    decide
  · simpa using setWidth_32_ne_zero nz0
  · change strlen.Covers base 0x1008#64
    decide

/-- The empty string: four steps, LDRB, CBZ (taken), MOVZ and RET, give `final s 0`. -/
theorem runs_empty (s : State) (entered : s.pc = base)
    (terminator : loadByte mem (s.readX .w64 0#5) = some 0#8) :
    Runs 4 ⟨s, mem⟩ ⟨final s 0, mem⟩ := by
  let a3 : State := ((((s.writeX .w32 1#5 ((0#8).setWidth 32)).setPC 0x1004#64).setPC
    0x101c#64).writeX .w64 0#5 0#64).setPC 0x1020#64
  have last : (⟨final s 0, mem⟩ : MState) = ⟨a3.setPC (a3.readX .w64 30#5), mem⟩ := rfl
  rw [last]
  refine .cons ?_ (step_0 loaded entered terminator)
    (.cons ?_ (step_4_taken loaded rfl ?_)
      (.cons ?_ (step_1c loaded rfl) (.cons ?_ (step_20 loaded rfl) (.zero _))))
  · change strlen.Covers base s.pc
    rw [entered]
    decide
  · change strlen.Covers base 0x1004#64
    decide
  · simp
  · change strlen.Covers base 0x101c#64
    decide
  · change strlen.Covers base 0x1020#64
    decide

/-- A string of `n ≥ 1` characters: `2 * n + 5` steps give `final s n`. Three steps before
the loop (`runs_head`), `2 * n` steps of the loop (`loop`), and SUB and RET after it. -/
theorem runs_nonempty (s : State) (n : Nat) (pos : 0 < n) (entered : s.pc = base)
    (chars : ∀ i, i < n →
      ∃ byte, loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 i) = some byte ∧ byte ≠ 0#8)
    (terminator : loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 n) = some 0#8) :
    Runs (2 * n + 5) ⟨s, mem⟩ ⟨final s n, mem⟩ := by
  obtain ⟨b0, ld0, nz0⟩ := chars 0 pos
  rw [show s.readX .w64 0#5 + BitVec.ofNat 64 0 = s.readX .w64 0#5 by simp] at ld0
  -- the three steps before the loop
  let a3 : State := ((((s.writeX .w32 1#5 (b0.setWidth 32)).setPC 0x1004#64).setPC
    0x1008#64).writeX .w64 1#5 ((((s.writeX .w32 1#5 (b0.setWidth 32)).setPC 0x1004#64).setPC
    0x1008#64).readX .w64 0#5)).setPC 0x100c#64
  have head : Runs 3 ⟨s, mem⟩ ⟨a3, mem⟩ := runs_head loaded s entered ld0 nz0
  -- the loop
  have x1 : a3.readX .w64 1#5 = s.readX .w64 0#5 + BitVec.ofNat 64 0 := by simp [a3]
  have body := loop loaded (s.readX .w64 0#5) n (fun i _ lt => chars i lt) terminator n 0
    (by omega) pos a3 rfl x1
  -- the two steps after the loop
  let a4 : State := loopEnd a3 (s.readX .w64 0#5 + BitVec.ofNat 64 n)
  have tail : Runs 2 ⟨a4, mem⟩ ⟨final s n, mem⟩ := by
    have last : (⟨final s n, mem⟩ : MState) =
        ⟨((a4.writeX .w64 0#5 (a4.readX .w64 1#5 - a4.readX .w64 0#5)).setPC 0x1018#64).setPC
          (((a4.writeX .w64 0#5 (a4.readX .w64 1#5 - a4.readX .w64 0#5)).setPC
            0x1018#64).readX .w64 30#5), mem⟩ := by
      congr 1
      apply state_ext_readX
      · intro r
        by_cases h0 : r = 0#5
        · subst h0
          simp [final, Nat.pos_iff_ne_zero.mp pos, a4, a3, loopEnd]
        · by_cases h1 : r = 1#5
          · subst h1
            simp [final, Nat.pos_iff_ne_zero.mp pos, a4, a3, loopEnd]
          · by_cases h2 : r = 2#5
            · subst h2
              simp [final, Nat.pos_iff_ne_zero.mp pos, a4, a3, loopEnd]
            · simp [final, Nat.pos_iff_ne_zero.mp pos, a4, a3, loopEnd, h0, h1, h2]
      · simp [final, Nat.pos_iff_ne_zero.mp pos, a4, a3, loopEnd]
      · simp [final, Nat.pos_iff_ne_zero.mp pos, a4, a3, loopEnd]
      · simp [final, Nat.pos_iff_ne_zero.mp pos, a4, a3, loopEnd]
    rw [last]
    refine .cons ?_ (step_14 loaded rfl) (.cons ?_ (step_18 loaded rfl) (.zero _))
    · change strlen.Covers base 0x1014#64
      decide
    · change strlen.Covers base 0x1018#64
      decide
  have all := (head.trans body).trans tail
  rwa [show 3 + 2 * n + 2 = 2 * n + 5 by omega] at all

/-- **For every memory and every string.** If the PC is `base`, the nine words are fetched
at `base`, X30 is not an address of the code, the bytes at X0, …, X0 + n − 1 load and are
not zero, and the byte at X0 + n loads as zero, then the fixture returns after `steps n`
instructions in `final s n`, with the memory unchanged. -/
theorem returns (s : State) (n : Nat) (entered : s.pc = base)
    (outside : ¬ strlen.Covers base (s.readX .w64 30#5))
    (chars : ∀ i, i < n →
      ∃ byte, loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 i) = some byte ∧ byte ≠ 0#8)
    (terminator : loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 n) = some 0#8) :
    strlen.Returns base (steps n) ⟨s, mem⟩ ⟨final s n, mem⟩ := by
  have runs : Runs (steps n) ⟨s, mem⟩ ⟨final s n, mem⟩ := by
    by_cases zero : n = 0
    · subst zero
      exact runs_empty loaded s entered (by simpa using terminator)
    · rw [steps, ite_eq_right zero]
      exact runs_nonempty loaded s n (Nat.pos_of_ne_zero zero) entered chars terminator
  have returned : (final s n).pc = s.readX .w64 30#5 := by
    unfold final
    split <;> rfl
  exact
    { entered := entered
      loaded := loaded
      ran := runs.1
      inside := runs.2
      returned := returned
      outside := by
        change ¬ strlen.Covers base (final s n).pc
        rw [returned]
        exact outside }

/-- `returns` with the string as a list of bytes: if the bytes of `str`, none of them zero,
are at X0, X0 + 1, … and a zero byte follows, the fixture returns after
`steps str.length` instructions in `final s str.length`. -/
theorem returns_string (s : State) (str : List (BitVec 8)) (entered : s.pc = base)
    (outside : ¬ strlen.Covers base (s.readX .w64 30#5))
    (holds : ∀ (i : Nat) (h : i < str.length),
      loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 i) = some str[i])
    (nonzero : ∀ b ∈ str, b ≠ 0#8)
    (terminator : loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 str.length) = some 0#8) :
    strlen.Returns base (steps str.length) ⟨s, mem⟩ ⟨final s str.length, mem⟩ :=
  returns loaded s str.length entered outside
    (fun i lt => ⟨str[i], holds i lt, nonzero _ (List.getElem_mem lt)⟩) terminator

/-! ## A string with no terminator: the run ends in `dataFault` -/

/-- A string of `n ≥ 1` characters with no terminator, as a run in the code: if the bytes
at X0, …, X0 + n − 1 load and are not zero and the byte at X0 + n cannot be loaded, then
`2 * n + 1` steps retire in the code, and the next step is a `dataFault`. -/
theorem faults_runs (s : State) (n : Nat) (pos : 0 < n) (entered : s.pc = base)
    (chars : ∀ i, i < n →
      ∃ byte, loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 i) = some byte ∧ byte ≠ 0#8)
    (unreadable : loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 n) = none) :
    ∃ t, Runs (2 * n + 1) ⟨s, mem⟩ t ∧ t.step = .dataFault := by
  obtain ⟨b0, ld0, nz0⟩ := chars 0 pos
  rw [show s.readX .w64 0#5 + BitVec.ofNat 64 0 = s.readX .w64 0#5 by simp] at ld0
  let a3 : State := ((((s.writeX .w32 1#5 (b0.setWidth 32)).setPC 0x1004#64).setPC
    0x1008#64).writeX .w64 1#5 ((((s.writeX .w32 1#5 (b0.setWidth 32)).setPC 0x1004#64).setPC
    0x1008#64).readX .w64 0#5)).setPC 0x100c#64
  have head : Runs 3 ⟨s, mem⟩ ⟨a3, mem⟩ := runs_head loaded s entered ld0 nz0
  have x1 : a3.readX .w64 1#5 = s.readX .w64 0#5 + BitVec.ofNat 64 0 := by simp [a3]
  obtain ⟨t, body, fault⟩ := loop_fault loaded (s.readX .w64 0#5) n
    (fun i _ lt => chars i lt) unreadable n 0 (by omega) pos a3 rfl x1
  refine ⟨t, ?_, fault⟩
  have all := head.trans body
  rwa [show 3 + 2 * (n - 1) = 2 * n + 1 by omega] at all

/-- **No terminator.** If the `n ≥ 1` bytes at X0, …, X0 + n − 1 load and are not zero and
the byte at X0 + n cannot be loaded, then `2 * n + 1` instructions retire, before each of
them the PC is in the code, and the next step is a `dataFault`. -/
theorem faults (s : State) (n : Nat) (pos : 0 < n) (entered : s.pc = base)
    (chars : ∀ i, i < n →
      ∃ byte, loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 i) = some byte ∧ byte ≠ 0#8)
    (unreadable : loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 n) = none) :
    ∃ t, Execution.run MState.stepOpt (2 * n + 1) ⟨s, mem⟩ = some t ∧
      Execution.SafePrefixes MState.stepOpt (fun m => strlen.Covers base m.core.pc)
        (2 * n + 1) ⟨s, mem⟩ ∧
      t.step = .dataFault := by
  obtain ⟨t, runs, fault⟩ := faults_runs loaded s n pos entered chars unreadable
  exact ⟨t, runs.1, runs.2, fault⟩

/-- The first load cannot be made: the first step is a `dataFault`. -/
theorem faults_at_entry (s : State) (entered : s.pc = base)
    (unreadable : loadByte mem (s.readX .w64 0#5) = none) :
    (⟨s, mem⟩ : MState).step = .dataFault :=
  step_0_fault loaded entered unreadable

end Returns

/-! ## The length is determined -/

/-- The hypotheses of `returns` determine `n` below `2^64`. The addresses X0 + i are added
on 64 bits, so `x0 + n` is the address `x0 + n % 2^64`. If `n` were `2^64` or more, that
address would be one of the first `n`, where the byte is not zero. -/
theorem length_lt {mem : Memory} {x0 : BitVec 64} {n : Nat}
    (chars : ∀ i, i < n →
      ∃ byte, loadByte mem (x0 + BitVec.ofNat 64 i) = some byte ∧ byte ≠ 0#8)
    (terminator : loadByte mem (x0 + BitVec.ofNat 64 n) = some 0#8) : n < 2 ^ 64 := by
  apply Decidable.byContradiction
  intro big
  obtain ⟨byte, ld, nonzero⟩ := chars (n % 2 ^ 64)
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.le_of_not_lt big))
  have same : BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [same, terminator] at ld
  exact nonzero (Option.some.inj ld).symm

/-! ## The memory of the examples, and the rows -/

/-- The memory of the examples holds the fixture's nine words at `base`: word `i` at
`base + 4 * i`. One check for all nine fetches. -/
theorem loaded (i : Nat) (h : i < strlen.words.length) :
    fetch memory (base + BitVec.ofNat 64 (4 * i)) = some strlen.words[i] := by
  revert i
  simp only [aarch64_image]
  decide

/-- `""` at `0x1_0000_000c`: 4 steps. -/
theorem run_empty :
    (Execution.run MState.stepOpt 4 ⟨entry 0x10000000c#64, memory⟩).map observe =
      some ⟨0x0#64, 0x0#64, 0xCAFEF00DCAFEF00D#64, 0x7ff8#64, ⟨true, false, true, false⟩,
        0x4000#64⟩ := by
  have ran : Execution.run MState.stepOpt 4 ⟨entry 0x10000000c#64, memory⟩ =
      some ⟨final (entry 0x10000000c#64) 0, memory⟩ :=
    (returns_string loaded (entry 0x10000000c#64) [] rfl
      (by decide) (by simp only [aarch64_image]; decide) (by decide)
      (by simp only [aarch64_image]; decide)).ran
  rw [ran]
  decide

/-- `"a"` at `0x1_0000_0006`: 7 steps. -/
theorem run_a :
    (Execution.run MState.stepOpt 7 ⟨entry 0x100000006#64, memory⟩).map observe =
      some ⟨0x1#64, 0x100000007#64, 0x0#64, 0x7ff8#64, ⟨true, false, true, false⟩,
        0x4000#64⟩ := by
  have ran : Execution.run MState.stepOpt 7 ⟨entry 0x100000006#64, memory⟩ =
      some ⟨final (entry 0x100000006#64) 1, memory⟩ :=
    (returns_string loaded (entry 0x100000006#64) [0x61] rfl
      (by decide) (by simp only [aarch64_image]; decide) (by decide)
      (by simp only [aarch64_image]; decide)).ran
  rw [ran]
  decide

/-- `"hello"` at `0x1_0000_0000`: 15 steps. -/
theorem run_hello :
    (Execution.run MState.stepOpt 15 ⟨entry 0x100000000#64, memory⟩).map observe =
      some ⟨0x5#64, 0x100000005#64, 0x0#64, 0x7ff8#64, ⟨true, false, true, false⟩,
        0x4000#64⟩ := by
  have ran : Execution.run MState.stepOpt 15 ⟨entry 0x100000000#64, memory⟩ =
      some ⟨final (entry 0x100000000#64) 5, memory⟩ :=
    (returns_string loaded (entry 0x100000000#64) [0x68, 0x65, 0x6c, 0x6c, 0x6f] rfl
      (by decide) (by simp only [aarch64_image]; decide) (by decide)
      (by simp only [aarch64_image]; decide)).ran
  rw [ran]
  decide

/-- The bytes `ff 80 01` at `0x1_0000_0008`: 11 steps. -/
theorem run_high_bytes :
    (Execution.run MState.stepOpt 11 ⟨entry 0x100000008#64, memory⟩).map observe =
      some ⟨0x3#64, 0x10000000b#64, 0x0#64, 0x7ff8#64, ⟨true, false, true, false⟩,
        0x4000#64⟩ := by
  have ran : Execution.run MState.stepOpt 11 ⟨entry 0x100000008#64, memory⟩ =
      some ⟨final (entry 0x100000008#64) 3, memory⟩ :=
    (returns_string loaded (entry 0x100000008#64) [0xff, 0x80, 0x01] rfl
      (by decide) (by simp only [aarch64_image]; decide) (by decide)
      (by simp only [aarch64_image]; decide)).ran
  rw [ran]
  decide

/-- `"llo"` at `0x1_0000_0002`, in the middle of `"hello"`: 11 steps. -/
theorem run_middle :
    (Execution.run MState.stepOpt 11 ⟨entry 0x100000002#64, memory⟩).map observe =
      some ⟨0x3#64, 0x100000005#64, 0x0#64, 0x7ff8#64, ⟨true, false, true, false⟩,
        0x4000#64⟩ := by
  have ran : Execution.run MState.stepOpt 11 ⟨entry 0x100000002#64, memory⟩ =
      some ⟨final (entry 0x100000002#64) 3, memory⟩ :=
    (returns_string loaded (entry 0x100000002#64) [0x6c, 0x6c, 0x6f] rfl
      (by decide) (by simp only [aarch64_image]; decide) (by decide)
      (by simp only [aarch64_image]; decide)).ran
  rw [ran]
  decide

/-- `"xyz"` at `0x1_0000_000d`, the last three bytes of the data region: the run of eight
steps has no result. That says only that the eight steps do not all retire;
`run_unterminated_faults` says which step it is and how it ends. -/
theorem run_unterminated :
    Execution.run MState.stepOpt 8 ⟨entry 0x10000000d#64, memory⟩ = none := by
  obtain ⟨t, ran, -, fault⟩ := faults loaded (entry 0x10000000d#64) 3 (by decide) rfl
    (fun i lt => ⟨[0x78#8, 0x79#8, 0x7a#8][i]'lt, by
      revert i
      simp only [aarch64_image]
      decide⟩)
    (by simp only [aarch64_image]; decide)
  have opt : t.stepOpt = none := by
    simp [MState.stepOpt, fault]
  rw [show (8 : Nat) = 2 * 3 + 1 + 1 from rfl, Execution.run_add, ran, Option.bind_some,
    Execution.run_succ, opt]
  rfl

/-- `"xyz"` at `0x1_0000_000d`, step by step: the three steps before the loop
(`runs_head`, with the byte `78` in W1) and two passes of the loop (`pass_again`, with the
bytes `79` and `7a`) retire. The state after these seven steps is read off with `observe`:
X0 is still `0x1_0000_000d`, X1 is `0x1_0000_000f`, the address of the last byte read, X2
is that byte, `7a`, and the PC is `0x100c`, at the load of the loop. The next step is that
load, at `0x1_0000_0010`, which is past the data region: `dataFault` (`step_c_fault`). -/
theorem run_unterminated_faults :
    ∃ t, Execution.run MState.stepOpt 7 ⟨entry 0x10000000d#64, memory⟩ = some t ∧
      observe t = ⟨0x10000000d#64, 0x10000000f#64, 0x7a#64, 0x7ff8#64,
        ⟨true, false, true, false⟩, 0x100c#64⟩ ∧ t.step = .dataFault := by
  have head := runs_head loaded (entry 0x10000000d#64) rfl (b0 := 0x78#8)
    (by simp only [aarch64_image]; decide) (by decide)
  have first := head.trans (pass_again loaded (by rfl) (byte := 0x79#8)
    (by simp only [aarch64_image]; decide) (by decide))
  have second := first.trans (pass_again loaded (by rfl) (byte := 0x7a#8)
    (by simp only [aarch64_image]; decide) (by decide))
  exact ⟨_, second.1, by decide,
    step_c_fault loaded (by rfl) (by simp only [aarch64_image]; decide)⟩

/-- X0 = `0x2000`, an address in no region: the first load faults. -/
theorem step_unmapped : (⟨entry 0x2000#64, memory⟩ : MState).step = .dataFault :=
  faults_at_entry loaded (entry 0x2000#64) rfl (by simp only [aarch64_image]; decide)

end Silmaril.Proofs.Machine.AArch64.Fixtures.Strlen
