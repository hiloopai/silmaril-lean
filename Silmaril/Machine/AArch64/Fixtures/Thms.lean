module

public import Silmaril.Machine.AArch64.Fixtures.Defs
public import Silmaril.Machine.AArch64.Step.Thms
public import Silmaril.Machine.AArch64.Decode.Thms
public import Silmaril.Machine.AArch64.State.Thms
import Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32

/-!
# AArch64 fixture `sat_add_u32`: from its entry to its RET, for all inputs

Statements about `Silmaril.Machine.AArch64.Fixtures.Defs`. The fixture is the three words
`ADDS W0, W0, W1`; `CSINV W0, W0, WZR, CC`; `RET` that the pinned listing
(`tools/aarch64-difftest/fixtures/pinned/words.txt`) has for the function
`sat_add_u32` of `examples/elf-ladder/01-leaf-arith/arith.c:34-37`, here put on one line:

```
u32 sat_add_u32(u32 a, u32 b) { u32 s = a + b; return s < a ? 0xffffffffu : s; }
```

## What "entry to RET" means here

`satAddU32.Returns base 3 start final` (`Fixture.Returns`): `start` is at the first word
and its memory holds the three words; exactly three instructions retire and give `final`;
before each of the three the PC is an address of the fixture's code; the PC of `final` is
the value X30 had in `start`; and that value is not an address of the code. So the run
leaves the code for the first time after the third instruction, and it leaves it to the
return address. The third word is a RET (`satAddU32_decodes`).

## The statements

* **The fixture.** `satAddU32_decodes`: the three words decode to ADDS, CSINV and RET, and
  none of them fails to decode. `SatAddU32.memory_wellFormed`: the memory of the examples is
  well-formed, so no fetch in it fails for a missing byte. `SatAddU32.fetch_0`,
  `SatAddU32.fetch_4`, `SatAddU32.fetch_8`: the three words are fetched at `0x1000`,
  `0x1004` and `0x1008`.
* **Runs.** `MState.run_succ_of_step`: a retired step is one step of a run.
  `SatAddU32.run_of_exec`: a run of three steps from the entry is the three decoded
  instructions executed in sequence, whatever the registers hold.
* **All inputs.** `SatAddU32.returns`: from every register state whose PC is the entry and
  whose X30 is not an address of the code, the fixture returns after three instructions in
  `SatAddU32.final`. `SatAddU32.run_eq`: the run alone, without the condition on X30.
* **What the final state is.** `SatAddU32.final_x0`: all 64 bits of X0 are the C result
  zero-extended. `SatAddU32.final_other`, `SatAddU32.final_sp`: every other register and SP
  are unchanged. `SatAddU32.final_pc`: the PC is the entry X30. `SatAddU32.final_nzcv`: the
  flags are those of Arm's arithmetic `AddWithCarry` on the entry W0 and W1.
* **The entry of the examples.** `SatAddU32.entry_returns`: `returns` at
  `SatAddU32.entry x0 x1`, for all 64-bit `x0` and `x1`.
* **The C function as numbers.** `satAddU32Spec_toNat`: as natural numbers the C result is
  `min (a + b) (2^32 - 1)`, the sum capped at the largest 32-bit number.
* **After the return.** `SatAddU32.step_after_return`: in the memory of the examples no
  further instruction retires after the return: the return address `0x4000` is not
  mapped, and a step there is a fetch fault. This is a fact about the memory of the
  examples, not about the function.
* **Seven rows.** `SatAddU32.run_small`, `run_zero_argument`, `run_signed_overflow`,
  `run_max_not_saturated`, `run_saturated_zero`, `run_saturated_nonzero`,
  `run_saturated_both_top`: seven runs on literals, with all of X0, the four flags and the
  PC at return written out. Beside each, `SatAddU32.spec_small` and so on: the C result for
  the same 32-bit arguments.

## The seven rows

The rows are evidence worked out by hand. Each is proved by `SatAddU32.run_of_exec` and
then by evaluating `Instr.exec` of the three instructions on the literals. They do not use
`SatAddU32.run_eq`, `SatAddU32.final` or `satAddU32Spec`, so they do not rest on the
argument of the all-inputs theorem. The expected X0 is a 64-bit literal.

| row | W0 | W1 | sum | N Z C V | W0 at return |
|---|---|---|---|---|---|
| `run_small` | `2` | `3` | `5` | 0 0 0 0 | `5` |
| `run_zero_argument` | `5` | `0` | `5` | 0 0 0 0 | `5` |
| `run_signed_overflow` | `0x7FFFFFFF` | `1` | `0x80000000` | 1 0 0 1 | `0x80000000` |
| `run_max_not_saturated` | `0xFFFFFFFE` | `1` | `0xFFFFFFFF` | 1 0 0 0 | `0xFFFFFFFF` |
| `run_saturated_zero` | `0xFFFFFFFF` | `1` | `0` | 0 1 1 0 | `0xFFFFFFFF` |
| `run_saturated_nonzero` | `0xFFFFFFFF` | `2` | `1` | 0 0 1 0 | `0xFFFFFFFF` |
| `run_saturated_both_top` | `0x80000000` | `0x80000000` | `0` | 0 1 1 1 | `0xFFFFFFFF` |

Why these seven:

1. `run_small`: no flag is set and the sum is returned.
2. `run_zero_argument`: the second argument is 0, so the sum is `a` itself and nothing
   wrapped. A C source misread as `s <= a` would saturate here, and on no other row.
3. `run_signed_overflow`: signed overflow is not unsigned overflow. V is 1 and C is 0, and
   the sum `0x80000000` is returned, not `0xFFFFFFFF`. A select on V would fail here.
4. `run_max_not_saturated`: the result is `0xFFFFFFFF` and it is the sum; nothing
   saturated. X0 at return is the same as in the next three rows. C, which is 0 here and 1
   there, is the flag that says the result is the sum and not the saturation value.
5. `run_saturated_zero`: the sum wraps to 0 and the result is `0xFFFFFFFF`. X0 enters as
   `0xDEADBEEF_FFFFFFFF`.
6. `run_saturated_nonzero`: the sum wraps to 1, so Z is 0. A CSINV on NE in place of CC
   would keep the sum here and would fail; it would pass row 5. X1 enters as
   `0x01234567_00000002`.
7. `run_saturated_both_top`: both arguments have bit 31 set; C and V are both 1.

Rows 5 and 6 enter with bits 63:32 of X0 or X1 not zero. The junk does not reach the
result: a 32-bit read ignores those bits and a 32-bit write clears them (Arm ARM
DDI 0487 M.d, C1.2.6.1, p. C1-351), and X0 at return is `0x00000000_FFFFFFFF`. For all
inputs this is `SatAddU32.final_x0`: X0 at return depends on W0 and W1 at entry only.

## Limits, and what is not claimed

* **The code address is fixed.** `SatAddU32.base` is `0x1000` in every theorem here. None
  of the three instructions has the PC as an operand, but nothing is stated for another
  address.
* **The hypothesis `outside` is needed.** `SatAddU32.returns` assumes that X30 at entry is
  not an address of the code. If X30 pointed into the code, the PC after the RET would be
  inside it, and the field `outside` of `Fixture.Returns` would be false.
  `SatAddU32.run_eq` has no such hypothesis.
* **The return address may be anything else.** It need not be mapped or aligned: the RET
  retires, and what a step at the return address does is not part of these statements.
* **The condition CC.** The all-inputs proof reads CC as "C is 0" (Arm ARM C1.2.4,
  Table C1-1, p. C1-350: `0011`, CC or LO, "Carry clear", `C == 0`).
* `satAddU32Spec` is the C source transcribed by hand; no C semantics is modelled, and no
  claim is made about the compiler or about the procedure call standard beyond the places
  of the two arguments, of the result and of the return address (`SatAddU32.entry`).
* The rows compare X0, the flags and the PC. The other registers, SP and the memory are
  covered by `SatAddU32.returns`, `SatAddU32.final_other` and `SatAddU32.final_sp` only.

Proofs longer than a few lines: module `Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32`.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

open Silmaril.Process (Memory Region)

/-! ## Runs -/

/-- A retired step is one step of a run. -/
theorem MState.run_succ_of_step {m next : MState} (h : m.step = .retired next) (n : Nat) :
    Execution.run MState.stepOpt (n + 1) m = Execution.run MState.stepOpt n next :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.run_succ_of_step h n

/-! ## The fixture -/

/-- The three words decode to `ADDS W0, W0, W1` (ADDS (shifted register), LSL #0, Arm ARM
C6.2.11), `CSINV W0, W0, WZR, CC` (C6.2.142) and `RET` with register 30 (C6.2.338). No
word gives `none`. -/
theorem satAddU32_decodes :
    satAddU32.words.map decode =
      [some (.addSubShifted .w32 .add true 0 0 1 .lsl 0),
       some (.condSelect .w32 .csinv 0 0 31 0b0011#4), some (.ret 30)] := by
  decide

/-! ## The C function as numbers -/

/-- As natural numbers, the C result is the sum capped at `2^32 - 1`: a saturating
addition. This is a statement about `satAddU32Spec` alone, in terms that do not use the
wrapped sum or the comparison of the C source. -/
theorem satAddU32Spec_toNat (a b : BitVec 32) :
    (satAddU32Spec a b).toNat = min (a.toNat + b.toNat) (2 ^ 32 - 1) :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.spec_toNat a b

namespace SatAddU32

/-- The memory of the examples is well-formed for the mapping granularity 4: one region of
12 bytes at `0x1000`, and each of its bytes has a value. So a fetch in it fails only for a
misaligned PC or for bytes that may not be executed (`fetch_eq_none_iff_of_wellFormed`). -/
theorem memory_wellFormed : memory.WellFormed 4 :=
  Image.wellFormed_iff.mp (by decide)

/-- The bytes `00 00 01 2b` at `0x1000` are the word `0x2b010000`, `ADDS W0, W0, W1`. -/
theorem fetch_0 : fetch memory 0x1000#64 = some 0x2b010000#32 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.fetch_0

/-- The bytes `00 30 9f 5a` at `0x1004` are `0x5a9f3000`, `CSINV W0, W0, WZR, CC`. -/
theorem fetch_4 : fetch memory 0x1004#64 = some 0x5a9f3000#32 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.fetch_4

/-- The bytes `c0 03 5f d6` at `0x1008` are `0xd65f03c0`, `RET`. -/
theorem fetch_8 : fetch memory 0x1008#64 = some 0xd65f03c0#32 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.fetch_8

/-- **The run is the three executed instructions in sequence.** From a register state `s`
whose PC is `base`, in the fixture's memory: if `Instr.exec` of the ADDS on the entry state
gives `m1`, of the CSINV on `m1` gives `m2`, and of the RET on `m2` gives `m3`, then a run
of three steps gives `m3`.

This is the fetch and decode part of the run and nothing else: it holds whatever the
registers hold, and says nothing about the values. The seven rows use it to reduce a run on
literals to three evaluations of `Instr.exec`. -/
theorem run_of_exec {s : State} (entered : s.pc = base) {m1 m2 m3 : MState}
    (adds : (Instr.addSubShifted .w32 .add true 0#5 0#5 1#5 .lsl 0#6).exec ⟨s, memory⟩ =
      .retired m1)
    (csinv : (Instr.condSelect .w32 .csinv 0#5 0#5 31#5 0b0011#4).exec m1 = .retired m2)
    (ret : (Instr.ret 30#5).exec m2 = .retired m3) :
    Execution.run MState.stepOpt 3 ⟨s, memory⟩ = some m3 :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.run_of_exec entered adds csinv ret

/-! ## All inputs -/

/-- **All inputs.** From every register state `s` whose PC is `base` and whose X30 is not
an address of the code, in the fixture's memory, `sat_add_u32` leaves its code after
exactly three instructions, to the address in X30, in the state `final s`: W0 is
`satAddU32Spec` of the entry W0 and W1, the PC is the entry X30, and the memory is
unchanged.

Nothing is assumed about the other registers, SP, the flags, or bits 63:32 of X0 and X1.
`outside` is needed: with X30 in the code, the PC after the RET would be in the code. -/
theorem returns (s : State) (entered : s.pc = base)
    (outside : ¬ satAddU32.Covers base (s.readX .w64 30#5)) :
    satAddU32.Returns base 3 ⟨s, memory⟩ ⟨final s, memory⟩ :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.returns s entered outside

/-- From every register state whose PC is `base`, three steps give `final s`. This is the
field `ran` of `returns`, without the hypothesis on X30. -/
theorem run_eq (s : State) (entered : s.pc = base) :
    Execution.run MState.stepOpt 3 ⟨s, memory⟩ = some ⟨final s, memory⟩ :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.run_eq s entered

/-! ## What the final state is -/

/-- All 64 bits of X0 at return: the C result of the entry W0 and W1, zero-extended. Bits
63:32 are zero whatever X0 and X1 held there at entry. -/
theorem final_x0 (s : State) :
    (final s).readX .w64 0#5 =
      (satAddU32Spec (s.readX .w32 0#5) (s.readX .w32 1#5)).setWidth 64 :=
  State.readX_writeX_w32 s (by decide) _

/-- Every register other than X0 is unchanged. For register 31 both sides are the zero
register. -/
theorem final_other (s : State) {r : Reg} (h : r ≠ 0#5) :
    (final s).readX .w64 r = s.readX .w64 r :=
  State.readX_writeX_other s h .w32 .w64 _

/-- The stack pointer is unchanged. -/
theorem final_sp (s : State) : (final s).sp = s.sp := by
  simp [final]

/-- The PC at return is the entry X30. -/
theorem final_pc (s : State) : (final s).pc = s.readX .w64 30#5 :=
  rfl

/-- The flags at return are those of Arm's arithmetic `AddWithCarry` on the entry W0 and W1
with carry-in 0 (`Spec.addWithCarry`; `shared_pseudocode.xml:41060-41070`): the flags of the
ADDS. CSINV and RET write no flag. -/
theorem final_nzcv (s : State) :
    (final s).nzcv = (Spec.addWithCarry (s.readX .w32 0#5) (s.readX .w32 1#5) false).2 :=
  congrArg Prod.snd (addWithCarry_eq_spec (s.readX .w32 0#5) (s.readX .w32 1#5) false)

/-! ## The entry of the examples -/

/-- `returns` at the entry state of the examples, for all 64-bit values of X0 and X1: the
PC of `entry` is `base`, and its X30 is `returnAddress` = `0x4000`, which is not an address
of the code. -/
theorem entry_returns (x0 x1 : BitVec 64) :
    satAddU32.Returns base 3 ⟨entry x0 x1, memory⟩ ⟨final (entry x0 x1), memory⟩ :=
  returns (entry x0 x1) rfl (by
    rw [show (entry x0 x1).readX .w64 30#5 = returnAddress from rfl]
    decide)

/-- **After the return, nothing more runs in the memory of the examples.** A step in the
state at return gives `fetchFault`: the PC is `returnAddress` = `0x4000`, and no region of
the fixture's memory is there. So a run of four steps from `entry x0 x1` does not exist.
This is a fact about the memory of the examples, which holds the three words and nothing
else; it says nothing about the function. -/
theorem step_after_return (x0 x1 : BitVec 64) :
    (⟨final (entry x0 x1), memory⟩ : MState).step = .fetchFault :=
  Silmaril.Proofs.Machine.AArch64.Fixtures.SatAddU32.step_at_return _ rfl

/-! ## Seven rows

Each row is a run on literals: X0 and X1 at entry, and all of X0, the flags N, Z, C, V and
the PC at return. Each proof is `run_of_exec`, then `decide` on the three evaluations of
`Instr.exec`. The `spec_` theorem beside a row is the C result for the same 32-bit
arguments. The module documentation says why these seven were chosen. -/

/-- `2 + 3 = 5`: no flag is set and the sum is returned. -/
theorem run_small :
    (Execution.run MState.stepOpt 3 ⟨entry 0x2#64 0x3#64, memory⟩).map observe =
      some ⟨0x5#64, ⟨false, false, false, false⟩, 0x4000#64⟩ := by
  rw [run_of_exec (s := entry 0x2#64 0x3#64) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_small`. -/
theorem spec_small : satAddU32Spec 0x2#32 0x3#32 = 0x5#32 := by decide

/-- `5 + 0 = 5`: with a zero argument the sum is the other argument, and nothing wrapped. -/
theorem run_zero_argument :
    (Execution.run MState.stepOpt 3 ⟨entry 0x5#64 0x0#64, memory⟩).map observe =
      some ⟨0x5#64, ⟨false, false, false, false⟩, 0x4000#64⟩ := by
  rw [run_of_exec (s := entry 0x5#64 0x0#64) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_zero_argument`. A source misread as `s <= a` would give
`0xFFFFFFFF` here. -/
theorem spec_zero_argument : satAddU32Spec 0x5#32 0x0#32 = 0x5#32 := by decide

/-- `0x7FFFFFFF + 1 = 0x80000000`: the signed sum overflows (V = 1) and the unsigned sum
does not (C = 0), so the sum is returned. -/
theorem run_signed_overflow :
    (Execution.run MState.stepOpt 3 ⟨entry 0x7FFFFFFF#64 0x1#64, memory⟩).map observe =
      some ⟨0x0000000080000000#64, ⟨true, false, false, true⟩, 0x4000#64⟩ := by
  rw [run_of_exec (s := entry 0x7FFFFFFF#64 0x1#64) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_signed_overflow`. -/
theorem spec_signed_overflow : satAddU32Spec 0x7FFFFFFF#32 0x1#32 = 0x80000000#32 := by
  decide

/-- `0xFFFFFFFE + 1 = 0xFFFFFFFF`: the largest sum that fits. C = 0, so the result is the
sum and not the saturation value, which is the same number. -/
theorem run_max_not_saturated :
    (Execution.run MState.stepOpt 3 ⟨entry 0xFFFFFFFE#64 0x1#64, memory⟩).map observe =
      some ⟨0x00000000FFFFFFFF#64, ⟨true, false, false, false⟩, 0x4000#64⟩ := by
  rw [run_of_exec (s := entry 0xFFFFFFFE#64 0x1#64) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_max_not_saturated`. -/
theorem spec_max_not_saturated : satAddU32Spec 0xFFFFFFFE#32 0x1#32 = 0xFFFFFFFF#32 := by
  decide

/-- `0xFFFFFFFF + 1` wraps to 0 (Z = 1, C = 1): the result saturates to `0xFFFFFFFF`. X0
enters as `0xDEADBEEF_FFFFFFFF`, and bits 63:32 of X0 are zero at return. -/
theorem run_saturated_zero :
    (Execution.run MState.stepOpt 3 ⟨entry 0xDEADBEEFFFFFFFFF#64 0x1#64, memory⟩).map
        observe =
      some ⟨0x00000000FFFFFFFF#64, ⟨false, true, true, false⟩, 0x4000#64⟩ := by
  rw [run_of_exec (s := entry 0xDEADBEEFFFFFFFFF#64 0x1#64) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_saturated_zero`: the arguments are the low 32 bits of X0 and
X1. -/
theorem spec_saturated_zero : satAddU32Spec 0xFFFFFFFF#32 0x1#32 = 0xFFFFFFFF#32 := by
  decide

/-- `0xFFFFFFFF + 2` wraps to 1 (Z = 0, C = 1): the result saturates. Z is 0 here, so a
select on NE in place of CC would keep the sum 1. X1 enters as `0x01234567_00000002`. -/
theorem run_saturated_nonzero :
    (Execution.run MState.stepOpt 3
        ⟨entry 0xFFFFFFFF#64 0x0123456700000002#64, memory⟩).map observe =
      some ⟨0x00000000FFFFFFFF#64, ⟨false, false, true, false⟩, 0x4000#64⟩ := by
  rw [run_of_exec (s := entry 0xFFFFFFFF#64 0x0123456700000002#64) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_saturated_nonzero`: the arguments are the low 32 bits of X0
and X1. -/
theorem spec_saturated_nonzero : satAddU32Spec 0xFFFFFFFF#32 0x2#32 = 0xFFFFFFFF#32 := by
  decide

/-- `0x80000000 + 0x80000000` wraps to 0 with C = 1 and V = 1: the result saturates. -/
theorem run_saturated_both_top :
    (Execution.run MState.stepOpt 3 ⟨entry 0x80000000#64 0x80000000#64, memory⟩).map
        observe =
      some ⟨0x00000000FFFFFFFF#64, ⟨false, true, true, true⟩, 0x4000#64⟩ := by
  rw [run_of_exec (s := entry 0x80000000#64 0x80000000#64) rfl rfl rfl rfl]
  decide

/-- The C result for row `run_saturated_both_top`. -/
theorem spec_saturated_both_top :
    satAddU32Spec 0x80000000#32 0x80000000#32 = 0xFFFFFFFF#32 := by
  decide

end SatAddU32

end Silmaril.Machine.AArch64
