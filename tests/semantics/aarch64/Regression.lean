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

-- The fixture `clamp_i32`: every word decodes, and to the seven expected instructions.
example : (clampI32.words.map decode).all Option.isSome = true := by decide
example : none ∉ clampI32.words.map decode := by decide

example :
    clampI32.words.map decode =
      [some (.addSubShifted .w32 .sub true 31 0 1 .lsl 0), some (.bCond 0b1011#4 4#19),
       some (.addSubShifted .w32 .sub true 31 0 2 .lsl 0),
       some (.condSelect .w32 .csel 0 0 2 0b1101#4), some (.ret 30),
       some (.logicalShifted .w32 .orr 0 31 1 .lsl 0), some (.ret 30)] :=
  clampI32_decodes

-- The bytes in memory, written out by hand: each word least significant byte first.
private def clampBytes : Image :=
  [(0x1000, [0x1f, 0x00, 0x01, 0x6b, 0x8b, 0x00, 0x00, 0x54, 0x1f, 0x00, 0x02, 0x6b,
     0x00, 0xd0, 0x82, 0x1a, 0xc0, 0x03, 0x5f, 0xd6, 0xe0, 0x03, 0x01, 0x2a,
     0xc0, 0x03, 0x5f, 0xd6])]

private def clampRegions : List Silmaril.Process.Region :=
  [{ base := 0x1000, size := 28, permissions := ⟨true, false, true⟩ }]

example : clampI32.image ClampI32.base [] = clampBytes := by decide
example : clampI32.regions ClampI32.base [] = clampRegions := by decide

-- The fixture memory is well-formed, by the theorem and by the check itself.
example : ClampI32.memory.WellFormed 4 := ClampI32.memory_wellFormed
example : Image.wellFormed 4 clampRegions clampBytes = true := by decide

-- Negative: without the last word, the second RET, the image is not well-formed.
example : Image.wellFormed 4 clampRegions [(0x1000, clampBytes[0].2.take 24)] = false := by
  decide

-- All inputs: entry to RET at a fresh symbolic state, in 4 or 5 steps.
example (s : State) (entered : s.pc = ClampI32.base)
    (outside : ¬ clampI32.Covers ClampI32.base (s.readX .w64 30#5)) :
    clampI32.Returns ClampI32.base (ClampI32.steps s) ⟨s, ClampI32.memory⟩
      ⟨ClampI32.final s, ClampI32.memory⟩ :=
  ClampI32.returns s entered outside

-- The same with the definitions written out: the C text on W0, W1 and W2 with signed
-- comparisons, 4 steps when `x < lo` and 5 when not, and the flags of the last CMP.
example (s : State) (entered : s.pc = 0x1000#64) (x lo hi : BitVec 32)
    (w0 : s.readX .w32 0#5 = x) (w1 : s.readX .w32 1#5 = lo) (w2 : s.readX .w32 2#5 = hi) :
    (Execution.run MState.stepOpt (if x.slt lo then 4 else 5) ⟨s, ClampI32.memory⟩).map
        SatAddU32.observe =
      some ⟨(if x.slt lo then lo else if hi.slt x then hi else x).setWidth 64,
        if x.slt lo then (Spec.addWithCarry x (~~~lo) true).2
          else (Spec.addWithCarry x (~~~hi) true).2,
        s.readX .w64 30#5⟩ := by
  have run := ClampI32.run_eq s entered
  rw [ClampI32.steps, ClampI32.below, w0, w1] at run
  rw [run, Option.map_some, SatAddU32.observe, ClampI32.final_x0, ClampI32.final_nzcv,
    ClampI32.final_pc, ClampI32.below, w0, w1, w2]
  rfl

-- The eleven rows: X0, X1 and X2 at entry and the number of steps; all of X0, N Z C V and
-- the PC at return.
private def clampRow (n : Nat) (x0 x1 x2 : BitVec 64) : Option SatAddU32.Observed :=
  (Execution.run MState.stepOpt n ⟨ClampI32.entry x0 x1 x2, ClampI32.memory⟩).map
    SatAddU32.observe

example :
    clampRow 4 0xDEADBEEFFFFFFFFB 0x0123456700000000 0xA =
      some ⟨0x0000000000000000, ⟨true, false, true, false⟩, 0x4000⟩ :=
  ClampI32.run_below
example :
    clampRow 5 0x14 0x0 0xCAFEF00D0000000A =
      some ⟨0x000000000000000A, ⟨false, false, true, false⟩, 0x4000⟩ :=
  ClampI32.run_above
example :
    clampRow 5 0x1234567800000007 0x0 0xA =
      some ⟨0x0000000000000007, ⟨true, false, false, false⟩, 0x4000⟩ :=
  ClampI32.run_in_range
example : clampRow 5 0x0 0x0 0xA = some ⟨0x0, ⟨true, false, false, false⟩, 0x4000⟩ :=
  ClampI32.run_at_lo
example : clampRow 5 0xA 0x0 0xA = some ⟨0xA, ⟨false, true, true, false⟩, 0x4000⟩ :=
  ClampI32.run_at_hi
example : clampRow 5 0x5 0xFFFFFFF6 0xA = some ⟨0x5, ⟨true, false, false, false⟩, 0x4000⟩ :=
  ClampI32.run_negative_lo
example : clampRow 4 0x80000000 0x1 0xA = some ⟨0x1, ⟨false, false, true, true⟩, 0x4000⟩ :=
  ClampI32.run_min_overflow
example :
    clampRow 5 0x7FFFFFFF 0xFFFFFFFF 0xA = some ⟨0xA, ⟨false, false, true, false⟩, 0x4000⟩ :=
  ClampI32.run_max_overflow
example :
    clampRow 4 0x5 0xAAAAAAAA0000000A 0x0 =
      some ⟨0x000000000000000A, ⟨true, false, false, false⟩, 0x4000⟩ :=
  ClampI32.run_crossed
example :
    clampRow 5 0xFFFFFFFFFFFFFFFB 0xFFFFFFF6 0xA =
      some ⟨0x00000000FFFFFFFB, ⟨true, false, true, false⟩, 0x4000⟩ :=
  ClampI32.run_negative_in_range
example :
    clampRow 5 0xA 0xA 0xBBBBBBBB00000000 =
      some ⟨0x0000000000000000, ⟨false, false, true, false⟩, 0x4000⟩ :=
  ClampI32.run_crossed_at_lo

-- The C result for the same 32-bit arguments.
example : clampI32Spec 0xFFFFFFFB 0x0 0xA = 0x0 := by decide
example : clampI32Spec 0x14 0x0 0xA = 0xA := by decide
example : clampI32Spec 0x7 0x0 0xA = 0x7 := by decide
example : clampI32Spec 0x0 0x0 0xA = 0x0 := by decide
example : clampI32Spec 0xA 0x0 0xA = 0xA := by decide
example : clampI32Spec 0x5 0xFFFFFFF6 0xA = 0x5 := by decide
example : clampI32Spec 0x80000000 0x1 0xA = 0x1 := by decide
example : clampI32Spec 0x7FFFFFFF 0xFFFFFFFF 0xA = 0xA := by decide
example : clampI32Spec 0x5 0xA 0x0 = 0xA := by decide
example : clampI32Spec 0xFFFFFFFB 0xFFFFFFF6 0xA = 0xFFFFFFFB := by decide
example : clampI32Spec 0xA 0xA 0x0 = 0x0 := by decide

-- The C result on integers: the text of the source, with signed comparisons.
example (x lo hi : BitVec 32) :
    (clampI32Spec x lo hi).toInt =
      if x.toInt < lo.toInt then lo.toInt else if hi.toInt < x.toInt then hi.toInt
        else x.toInt :=
  clampI32Spec_toInt x lo hi

-- `Returns` starts at the first word, in a memory that holds the fixture's words; the last
-- word is the second RET.
example (x0 x1 x2 : BitVec 64) :
    (ClampI32.entry x0 x1 x2).pc = 0x1000#64 ∧
      fetch ClampI32.memory (0x1000#64 + BitVec.ofNat 64 (4 * 6)) = some 0xd65f03c0#32 :=
  ⟨(ClampI32.entry_returns x0 x1 x2).entered,
    (ClampI32.entry_returns x0 x1 x2).loaded 6 (by decide)⟩

-- Negative: a row with a wrong X0 literal is refuted. The first is the result of an
-- unsigned comparison, which finds `0xFFFFFFFB` above `hi`; the second is a 64-bit MOV, which
-- keeps the junk that X1 had in bits 63:32 at entry; the third is a write that extends the
-- result with its sign bit; the fourth is the result of a first test `x <= lo`.
--
-- These four checks and the flags check below cannot fail by themselves. Each rewrites
-- with the proved row above and then compares two literals, so it would hold for any other
-- wrong literal as well. The evidence is the row. A check here follows from it and shows a
-- reader what the wrong reading would give.
example :
    clampRow 4 0xDEADBEEFFFFFFFFB 0x0123456700000000 0xA ≠
      some ⟨0x000000000000000A, ⟨true, false, true, false⟩, 0x4000⟩ := by
  rw [show clampRow 4 0xDEADBEEFFFFFFFFB 0x0123456700000000 0xA = _ from ClampI32.run_below]
  decide

example :
    clampRow 4 0x5 0xAAAAAAAA0000000A 0x0 ≠
      some ⟨0xAAAAAAAA0000000A, ⟨true, false, false, false⟩, 0x4000⟩ := by
  rw [show clampRow 4 0x5 0xAAAAAAAA0000000A 0x0 = _ from ClampI32.run_crossed]
  decide

example :
    clampRow 5 0xFFFFFFFFFFFFFFFB 0xFFFFFFF6 0xA ≠
      some ⟨0xFFFFFFFFFFFFFFFB, ⟨true, false, true, false⟩, 0x4000⟩ := by
  rw [show clampRow 5 0xFFFFFFFFFFFFFFFB 0xFFFFFFF6 0xA = _ from
    ClampI32.run_negative_in_range]
  decide

example :
    clampRow 5 0xA 0xA 0xBBBBBBBB00000000 ≠
      some ⟨0x000000000000000A, ⟨false, false, true, false⟩, 0x4000⟩ := by
  rw [show clampRow 5 0xA 0xA 0xBBBBBBBB00000000 = _ from ClampI32.run_crossed_at_lo]
  decide

-- Negative: a row with wrong flags is refuted. `0x80000000 - 1` overflows as a signed
-- subtraction, so V is 1 at return; the row with V = 0 does not hold. As above, this
-- follows from the proved row.
example :
    clampRow 4 0x80000000 0x1 0xA ≠ some ⟨0x1, ⟨false, false, true, false⟩, 0x4000⟩ := by
  rw [show clampRow 4 0x80000000 0x1 0xA = _ from ClampI32.run_min_overflow]
  decide

-- The fixture `strlen`: every word decodes, and to the nine expected instructions.
example : (strlen.words.map decode).all Option.isSome = true := by decide
example : none ∉ strlen.words.map decode := by decide

example :
    strlen.words.map decode =
      [some (.loadStoreImm .ldrb 1 0 (.unsignedOffset 0)), some (.compareBranch .w32 .cbz 1 6#19),
       some (.logicalShifted .w64 .orr 1 31 0 .lsl 0), some (.loadStoreImm .ldrb 2 1 (.preIndex 1)),
       some (.compareBranch .w32 .cbnz 2 0x7ffff#19),
       some (.addSubShifted .w64 .sub false 0 1 0 .lsl 0), some (.ret 30),
       some (.moveWide .w64 .movz 0 0#16 0#2), some (.ret 30)] :=
  strlen_decodes

-- The bytes in memory, written out by hand: each word least significant byte first, then
-- the sixteen data bytes at 4 GiB, so every address needs more than 32 bits.
private def strlenBytes : Image :=
  [(0x1000, [0x01, 0x00, 0x40, 0x39, 0xc1, 0x00, 0x00, 0x34, 0xe1, 0x03, 0x00, 0xaa,
     0x22, 0x1c, 0x40, 0x38, 0xe2, 0xff, 0xff, 0x35, 0x20, 0x00, 0x00, 0xcb,
     0xc0, 0x03, 0x5f, 0xd6, 0x00, 0x00, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6]),
   (0x100000000, [0x68, 0x65, 0x6c, 0x6c, 0x6f, 0x00, 0x61, 0x00,
     0xff, 0x80, 0x01, 0x00, 0x00, 0x78, 0x79, 0x7a])]

private def strlenRegions : List Silmaril.Process.Region :=
  [{ base := 0x1000, size := 36, permissions := ⟨true, false, true⟩ },
   { base := 0x100000000, size := 16, permissions := ⟨true, true, false⟩ }]

example : strlen.image Strlen.base Strlen.dataImage = strlenBytes := by decide
example : strlen.regions Strlen.base [Strlen.dataRegion] = strlenRegions := by decide

-- The fixture memory is well-formed, by the theorem and by the check itself, and it holds
-- the nine words.
example : Strlen.memory.WellFormed 4 := Strlen.memory_wellFormed
example : Image.wellFormed 4 strlenRegions strlenBytes = true := by decide
example :
    fetch Strlen.memory (0x1000#64 + BitVec.ofNat 64 (4 * 8)) = some 0xd65f03c0#32 :=
  Strlen.loaded 8 (by decide)

-- Negative: without the last data byte the image is not well-formed.
example :
    Image.wellFormed 4 strlenRegions
        [strlenBytes[0], (0x100000000, strlenBytes[1].2.take 15)] = false := by
  decide

-- All strings: entry to RET at a fresh symbolic memory and state, in 4 or `2 * n + 5`
-- steps.
example {mem : Silmaril.Process.Memory}
    (loaded : ∀ (i : Nat) (h : i < strlen.words.length),
      fetch mem (Strlen.base + BitVec.ofNat 64 (4 * i)) = some strlen.words[i])
    (s : State) (n : Nat) (entered : s.pc = Strlen.base)
    (outside : ¬ strlen.Covers Strlen.base (s.readX .w64 30#5))
    (chars : ∀ i, i < n →
      ∃ byte, loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 i) = some byte ∧ byte ≠ 0#8)
    (terminator : loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 n) = some 0#8) :
    strlen.Returns Strlen.base (Strlen.steps n) ⟨s, mem⟩ ⟨Strlen.final s n, mem⟩ :=
  Strlen.returns loaded s n entered outside chars terminator

-- The same with the definitions written out: the nine words at `0x1000`, 4 steps for the
-- empty string and `2 * n + 5` otherwise; then the memory is the same, X0 is `n`, the PC is
-- the entry X30, and the flags and SP are those at entry.
example {mem : Silmaril.Process.Memory}
    (loaded : ∀ (i : Nat) (h : i < 9),
      fetch mem (0x1000#64 + BitVec.ofNat 64 (4 * i)) =
        some [0x39400001#32, 0x340000c1#32, 0xaa0003e1#32, 0x38401c22#32, 0x35ffffe2#32,
          0xcb000020#32, 0xd65f03c0#32, 0xd2800000#32, 0xd65f03c0#32][i])
    (s : State) (n : Nat) (entered : s.pc = 0x1000#64)
    (outside : ¬ strlen.Covers 0x1000#64 (s.readX .w64 30#5))
    (chars : ∀ i, i < n →
      ∃ byte, loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 i) = some byte ∧ byte ≠ 0#8)
    (terminator : loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 n) = some 0#8) :
    ∃ t, Execution.run MState.stepOpt (if n = 0 then 4 else 2 * n + 5) ⟨s, mem⟩ = some t ∧
      t.memory = mem ∧ t.core.readX .w64 0#5 = BitVec.ofNat 64 n ∧
      t.core.pc = s.readX .w64 30#5 ∧ t.core.nzcv = s.nzcv ∧ t.core.sp = s.sp :=
  ⟨_, (Strlen.returns loaded s n entered outside chars terminator).ran, rfl,
    Strlen.final_x0 s n, Strlen.final_pc s n, Strlen.final_frame s n⟩

-- The string as a list of bytes.
example {mem : Silmaril.Process.Memory}
    (loaded : ∀ (i : Nat) (h : i < strlen.words.length),
      fetch mem (Strlen.base + BitVec.ofNat 64 (4 * i)) = some strlen.words[i])
    (s : State) (str : List (BitVec 8)) (entered : s.pc = Strlen.base)
    (outside : ¬ strlen.Covers Strlen.base (s.readX .w64 30#5))
    (holds : ∀ (i : Nat) (h : i < str.length),
      loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 i) = some str[i])
    (nonzero : ∀ b ∈ str, b ≠ 0#8)
    (terminator : loadByte mem (s.readX .w64 0#5 + BitVec.ofNat 64 str.length) = some 0#8) :
    strlen.Returns Strlen.base (Strlen.steps str.length) ⟨s, mem⟩
      ⟨Strlen.final s str.length, mem⟩ :=
  Strlen.returns_string loaded s str entered outside holds nonzero terminator

-- The final state, register by register.
example (s : State) (n : Nat) : (Strlen.final s n).readX .w64 0#5 = BitVec.ofNat 64 n :=
  Strlen.final_x0 s n
example (s : State) (n : Nat) : (Strlen.final s n).pc = s.readX .w64 30#5 :=
  Strlen.final_pc s n
example (s : State) (n : Nat) :
    (Strlen.final s n).nzcv = s.nzcv ∧ (Strlen.final s n).sp = s.sp :=
  Strlen.final_frame s n
example (s : State) (n : Nat) {r : Reg} (h0 : r ≠ 0#5) (h1 : r ≠ 1#5) (h2 : r ≠ 2#5) :
    (Strlen.final s n).readX .w64 r = s.readX .w64 r :=
  Strlen.final_other s n h0 h1 h2
example (s : State) : (Strlen.final s 7).readX .w64 30#5 = s.readX .w64 30#5 :=
  Strlen.final_other s 7 (by decide) (by decide) (by decide)
example : Strlen.steps 0 = 4 ∧ Strlen.steps 1 = 7 ∧ Strlen.steps 5 = 15 := by decide

-- The five rows: X0 at entry and the number of steps; all of X0, X1 and X2, SP, N Z C V
-- and the PC at return. X1 and X2 enter as `0xDEADBEEF_DEADBEEF` and `0xCAFEF00D_CAFEF00D`,
-- SP as `0x7ff8`, the flags as 1 0 1 0.
private def strlenRow (n : Nat) (x0 : BitVec 64) : Option Strlen.Observed :=
  (Execution.run MState.stepOpt n ⟨Strlen.entry x0, Strlen.memory⟩).map Strlen.observe

example :
    strlenRow 4 0x10000000c =
      some ⟨0x0, 0x0, 0xCAFEF00DCAFEF00D, 0x7ff8, ⟨true, false, true, false⟩, 0x4000⟩ :=
  Strlen.run_empty
example :
    strlenRow 7 0x100000006 =
      some ⟨0x1, 0x100000007, 0x0, 0x7ff8, ⟨true, false, true, false⟩, 0x4000⟩ :=
  Strlen.run_a
example :
    strlenRow 15 0x100000000 =
      some ⟨0x5, 0x100000005, 0x0, 0x7ff8, ⟨true, false, true, false⟩, 0x4000⟩ :=
  Strlen.run_hello
example :
    strlenRow 11 0x100000008 =
      some ⟨0x3, 0x10000000b, 0x0, 0x7ff8, ⟨true, false, true, false⟩, 0x4000⟩ :=
  Strlen.run_high_bytes
example :
    strlenRow 11 0x100000002 =
      some ⟨0x3, 0x100000005, 0x0, 0x7ff8, ⟨true, false, true, false⟩, 0x4000⟩ :=
  Strlen.run_middle

-- The two rows that fault: a string with no terminator before its region ends, and a
-- pointer to an address in no region.
example : Execution.run MState.stepOpt 8 ⟨Strlen.entry 0x10000000d, Strlen.memory⟩ = none :=
  Strlen.run_unterminated
example :
    ∃ t, Execution.run MState.stepOpt 7 ⟨Strlen.entry 0x10000000d, Strlen.memory⟩ = some t ∧
      Strlen.observe t = ⟨0x10000000d, 0x10000000f, 0x7a, 0x7ff8, ⟨true, false, true, false⟩,
        0x100c⟩ ∧ t.step = .dataFault :=
  Strlen.run_unterminated_faults
example : (⟨Strlen.entry 0x2000, Strlen.memory⟩ : MState).step = .dataFault :=
  Strlen.step_unmapped

-- With no terminator, eight steps give no state, and seven steps give one: the seven
-- instructions before the load that fails retire.
example (t : MState) :
    Execution.run MState.stepOpt 8 ⟨Strlen.entry 0x10000000d#64, Strlen.memory⟩ ≠ some t := by
  rw [Strlen.run_unterminated]
  exact nofun

example :
    ∃ t, Execution.run MState.stepOpt 7 ⟨Strlen.entry 0x10000000d, Strlen.memory⟩ = some t ∧
      t.step = .dataFault := by
  obtain ⟨t, ran, -, fault⟩ := Strlen.faults Strlen.loaded (Strlen.entry 0x10000000d#64) 3
    (by decide) rfl
    (fun i lt => ⟨[0x78#8, 0x79#8, 0x7a#8][i]'lt, by
      revert i
      simp only [aarch64_image]
      decide⟩)
    (by simp only [aarch64_image]; decide)
  exact ⟨t, ran, fault⟩

-- Negative: a row with a wrong literal is refuted. For `"hello"`: X0 as the address of the
-- terminator and not the length; a length that is one short; a length that is one long.
-- For the bytes `ff 80 01`: X0 = 0, the byte `ff` taken for a terminator, and X0 = 1, the
-- byte `80` taken for one. For the empty string: X2 = 0, a write to X2 on the way that
-- does not load into it.
--
-- These six checks cannot fail by themselves. Each rewrites with the proved row above and
-- then compares two literals, so it would hold for any other wrong literal as well. The
-- evidence is the row. A check here follows from it and shows a reader what the wrong
-- reading would give.
example :
    strlenRow 15 0x100000000 ≠
      some ⟨0x100000005, 0x100000005, 0x0, 0x7ff8, ⟨true, false, true, false⟩, 0x4000⟩ := by
  rw [show strlenRow 15 0x100000000 = _ from Strlen.run_hello]
  decide

example :
    strlenRow 15 0x100000000 ≠
      some ⟨0x4, 0x100000005, 0x0, 0x7ff8, ⟨true, false, true, false⟩, 0x4000⟩ := by
  rw [show strlenRow 15 0x100000000 = _ from Strlen.run_hello]
  decide

example :
    strlenRow 15 0x100000000 ≠
      some ⟨0x6, 0x100000005, 0x0, 0x7ff8, ⟨true, false, true, false⟩, 0x4000⟩ := by
  rw [show strlenRow 15 0x100000000 = _ from Strlen.run_hello]
  decide

example :
    strlenRow 11 0x100000008 ≠
      some ⟨0x0, 0x10000000b, 0x0, 0x7ff8, ⟨true, false, true, false⟩, 0x4000⟩ := by
  rw [show strlenRow 11 0x100000008 = _ from Strlen.run_high_bytes]
  decide

example :
    strlenRow 11 0x100000008 ≠
      some ⟨0x1, 0x10000000b, 0x0, 0x7ff8, ⟨true, false, true, false⟩, 0x4000⟩ := by
  rw [show strlenRow 11 0x100000008 = _ from Strlen.run_high_bytes]
  decide

example :
    strlenRow 4 0x10000000c ≠
      some ⟨0x0, 0x0, 0x0, 0x7ff8, ⟨true, false, true, false⟩, 0x4000⟩ := by
  rw [show strlenRow 4 0x10000000c = _ from Strlen.run_empty]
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

-- The litmus tests `subs-carry-polarity` and `subs-carry-polarity-borrow` pass: after
-- `5 - 3` the carry is 1, and after `3 - 5` it is 0.
example : subsCarryPolarity.Passes := subsCarryPolarity_passes
example :
    subsCarryPolarity.initial.step =
      .retired ⟨subsCarryPolarityAfter, subsCarryPolarity.memory⟩ :=
  subsCarryPolarity_passes
example : subsCarryPolarity.words = [0x6b020020#32] := by decide
example : subsCarryPolarity.core.pc = subsCarryPolarity.base := subsCarryPolarity_entry
example : subsCarryPolarity.memory.WellFormed 4 := subsCarryPolarity_memory_wellFormed
example : subsCarryPolarity.core.readX .w32 1#5 = 5#32 := by decide
example : subsCarryPolarity.core.readX .w32 2#5 = 3#32 := by decide
example : subsCarryPolarityAfter.readX .w64 0#5 = 0x0000000000000002#64 := by decide
example : subsCarryPolarityAfter.nzcv = ⟨false, false, true, false⟩ := by decide
example : subsCarryPolarityAfter.pc = 0x1004#64 := by decide

example : subsCarryPolarityBorrow.Passes := subsCarryPolarityBorrow_passes
example :
    subsCarryPolarityBorrow.initial.step =
      .retired ⟨subsCarryPolarityBorrowAfter, subsCarryPolarityBorrow.memory⟩ :=
  subsCarryPolarityBorrow_passes
example : subsCarryPolarityBorrow.words = [0x6b020020#32] := by decide
example : subsCarryPolarityBorrow.core.pc = subsCarryPolarityBorrow.base :=
  subsCarryPolarityBorrow_entry
example : subsCarryPolarityBorrow.memory.WellFormed 4 :=
  subsCarryPolarityBorrow_memory_wellFormed
example : subsCarryPolarityBorrow.core.readX .w32 1#5 = 3#32 := by decide
example : subsCarryPolarityBorrow.core.readX .w32 2#5 = 5#32 := by decide
example : subsCarryPolarityBorrowAfter.readX .w64 0#5 = 0x00000000FFFFFFFE#64 := by decide
example : subsCarryPolarityBorrowAfter.nzcv = ⟨true, false, false, false⟩ := by decide
example : subsCarryPolarityBorrowAfter.pc = 0x1004#64 := by decide

-- Negative: with the expectation of the x86 polarity, the carry as the borrow, a test does
-- not pass: C = 0 after `5 - 3`, and C = 1 after `3 - 5`.
--
-- These two checks and the one after them cannot fail by themselves. Each uses the proved
-- `_passes` theorem above and then compares two literals, so it would hold for any other
-- wrong expectation as well. The evidence is the `_passes` theorem. A check here follows
-- from it and shows a reader what the wrong reading would give.
example :
    ¬ ({ subsCarryPolarity with
          expected := fun memory =>
            .retired ⟨subsCarryPolarityAfter.setNZCV ⟨false, false, false, false⟩, memory⟩ } :
        Litmus).Passes := by
  intro wrong
  have same := wrong.symm.trans subsCarryPolarity_passes
  exact absurd (congrArg (fun m : MState => m.core.nzcv.c) (Outcome.retired.inj same))
    (by decide)

example :
    ¬ ({ subsCarryPolarityBorrow with
          expected := fun memory =>
            .retired ⟨subsCarryPolarityBorrowAfter.setNZCV ⟨true, false, true, false⟩,
              memory⟩ } : Litmus).Passes := by
  intro wrong
  have same := wrong.symm.trans subsCarryPolarityBorrow_passes
  exact absurd (congrArg (fun m : MState => m.core.nzcv.c) (Outcome.retired.inj same))
    (by decide)

-- Negative: the borrow test with a sign-extended X0 does not pass either. This too follows
-- from `subsCarryPolarityBorrow_passes`.
example :
    subsCarryPolarityBorrow.initial.step ≠ .retired
      ⟨((subsCarryPolarityBorrowBefore.writeX .w64 0#5 0xFFFFFFFFFFFFFFFE#64).setNZCV
        ⟨true, false, false, false⟩).setPC 0x1004#64, subsCarryPolarityBorrow.memory⟩ := by
  rw [show subsCarryPolarityBorrow.initial.step = _ from subsCarryPolarityBorrow_passes]
  exact fun same => absurd (congrArg (fun m : MState => m.core.readX .w64 0#5)
    (Outcome.retired.inj same)) (by decide)

-- The carry is not the borrow, as stated in the library.
example :
    subsCarryPolarity.initial.step ≠ .retired
      ⟨subsCarryPolarityAfter.setNZCV ⟨false, false,
          decide ((subsCarryPolarityBefore.readX .w32 1#5).toNat <
            (subsCarryPolarityBefore.readX .w32 2#5).toNat), false⟩,
        subsCarryPolarity.memory⟩ :=
  subsCarryPolarity_not_x86

-- The ten litmus tests below follow one pattern. For each: the test passes, in the form
-- `Passes` and written out; the words; the values before and after, read back; the same
-- outcome for the relation `Step`; and a wrong expectation that does not pass.
--
-- The `Step` examples are corollaries of the `_passes` theorems through `Step.iff_step`, not
-- independent evidence. The negatives cannot fail by themselves either: each uses the proved
-- `_passes` theorem and then compares two values, so it would hold for any other wrong
-- expectation as well. They show a reader what the wrong reading would give.

-- `add-imm-sp-vs-zr`: register 31 in the first source operand of ADD (immediate) is SP.
example : addImmSpVsZr.Passes := addImmSpVsZr_passes
example :
    addImmSpVsZr.initial.step = .retired ⟨addImmSpVsZrAfter, addImmSpVsZr.memory⟩ :=
  addImmSpVsZr_passes
example : addImmSpVsZr.words = [0x910043e0#32] := by decide
example : addImmSpVsZr.core.sp = 0x0000FFFFFFFFFFF0#64 := by decide
example : addImmSpVsZrAfter.readX .w64 0#5 = 0x0001000000000000#64 := by decide
example : addImmSpVsZrAfter.sp = 0x0000FFFFFFFFFFF0#64 := by decide
example : addImmSpVsZrAfter.nzcv = ⟨true, false, true, false⟩ := by decide
example : addImmSpVsZrAfter.pc = 0x1004#64 := by decide
example : Step addImmSpVsZr.initial (addImmSpVsZr.expected addImmSpVsZr.memory) :=
  Step.iff_step.mpr addImmSpVsZr_passes

-- Negative: with 31 read as the zero register, X0 would be `0x10`.
example :
    ¬ ({ addImmSpVsZr with
          expected := fun memory =>
            .retired ⟨(addImmSpVsZrBefore.writeX .w64 0#5 0x10#64).setPC 0x1004#64, memory⟩ } :
        Litmus).Passes := by
  intro wrong
  have same := wrong.symm.trans addImmSpVsZr_passes
  exact absurd (congrArg (fun m : MState => m.core.readX .w64 0#5) (Outcome.retired.inj same))
    (by decide)

-- `add-imm-sp-vs-zr-dest`: register 31 as the destination of ADD (immediate) is SP.
example : addImmSpVsZrDest.Passes := addImmSpVsZrDest_passes
example :
    addImmSpVsZrDest.initial.step =
      .retired ⟨addImmSpVsZrDestAfter, addImmSpVsZrDest.memory⟩ :=
  addImmSpVsZrDest_passes
example : addImmSpVsZrDest.words = [0x9100401f#32] := by decide
example : addImmSpVsZrDest.core.sp = 0x7FF0#64 := by decide
example : addImmSpVsZrDestAfter.sp = 0x0001000000000000#64 := by decide
example : addImmSpVsZrDestAfter.readX .w64 0#5 = 0x0000FFFFFFFFFFF0#64 := by decide
example : addImmSpVsZrDestAfter.nzcv = ⟨true, false, true, false⟩ := by decide
example : addImmSpVsZrDestAfter.pc = 0x1004#64 := by decide
example : Step addImmSpVsZrDest.initial (addImmSpVsZrDest.expected addImmSpVsZrDest.memory) :=
  Step.iff_step.mpr addImmSpVsZrDest_passes

-- Negative: with the write to 31 discarded, SP would stay `0x7FF0`.
example :
    ¬ ({ addImmSpVsZrDest with
          expected := fun memory => .retired ⟨addImmSpVsZrDestBefore.setPC 0x1004#64, memory⟩ } :
        Litmus).Passes := by
  intro wrong
  have same := wrong.symm.trans addImmSpVsZrDest_passes
  exact absurd (congrArg (fun m : MState => m.core.sp) (Outcome.retired.inj same)) (by decide)

-- `add-imm-sp-vs-zr-shifted`: register 31 in the first source operand of ADD (shifted
-- register) is the zero register.
example : addImmSpVsZrShifted.Passes := addImmSpVsZrShifted_passes
example :
    addImmSpVsZrShifted.initial.step =
      .retired ⟨addImmSpVsZrShiftedAfter, addImmSpVsZrShifted.memory⟩ :=
  addImmSpVsZrShifted_passes
example : addImmSpVsZrShifted.words = [0x8b0103e0#32] := by decide
example : addImmSpVsZrShifted.core.readX .w64 1#5 = 5#64 := by decide
example : addImmSpVsZrShiftedAfter.readX .w64 0#5 = 0x0000000000000005#64 := by decide
example : addImmSpVsZrShiftedAfter.sp = 0x0000FFFFFFFFFFF0#64 := by decide
example : addImmSpVsZrShiftedAfter.nzcv = ⟨true, false, true, false⟩ := by decide
example : addImmSpVsZrShiftedAfter.pc = 0x1004#64 := by decide
example :
    Step addImmSpVsZrShifted.initial (addImmSpVsZrShifted.expected addImmSpVsZrShifted.memory) :=
  Step.iff_step.mpr addImmSpVsZrShifted_passes

-- Negative: with 31 read as SP, X0 would be `0x0000FFFFFFFFFFF5`.
example :
    ¬ ({ addImmSpVsZrShifted with
          expected := fun memory =>
            .retired ⟨(addImmSpVsZrShiftedBefore.writeX .w64 0#5
              0x0000FFFFFFFFFFF5#64).setPC 0x1004#64, memory⟩ } : Litmus).Passes := by
  intro wrong
  have same := wrong.symm.trans addImmSpVsZrShifted_passes
  exact absurd (congrArg (fun m : MState => m.core.readX .w64 0#5) (Outcome.retired.inj same))
    (by decide)

-- `add-imm-sp-vs-zr-shifted-dest`: register 31 as the destination of ADD (shifted register)
-- is the zero register, and the write is discarded.
example : addImmSpVsZrShiftedDest.Passes := addImmSpVsZrShiftedDest_passes
example :
    addImmSpVsZrShiftedDest.initial.step =
      .retired ⟨addImmSpVsZrShiftedDestAfter, addImmSpVsZrShiftedDest.memory⟩ :=
  addImmSpVsZrShiftedDest_passes
example : addImmSpVsZrShiftedDest.words = [0x8b01001f#32] := by decide
example : addImmSpVsZrShiftedDestAfter.sp = 0x0000FFFFFFFFFFF0#64 := by decide
example : addImmSpVsZrShiftedDestAfter.readX .w64 0#5 = 0x0000000000007FF0#64 := by decide
example : addImmSpVsZrShiftedDestAfter.pc = 0x1004#64 := by decide
example :
    Step addImmSpVsZrShiftedDest.initial
      (addImmSpVsZrShiftedDest.expected addImmSpVsZrShiftedDest.memory) :=
  Step.iff_step.mpr addImmSpVsZrShiftedDest_passes

-- Negative: with 31 written as SP, SP would be `0x8000`.
example :
    ¬ ({ addImmSpVsZrShiftedDest with
          expected := fun memory =>
            .retired ⟨{ addImmSpVsZrShiftedDestBefore.setPC 0x1004#64 with sp := 0x8000#64 },
              memory⟩ } : Litmus).Passes := by
  intro wrong
  have same := wrong.symm.trans addImmSpVsZrShiftedDest_passes
  exact absurd (congrArg (fun m : MState => m.core.sp) (Outcome.retired.inj same)) (by decide)

-- `ldr-xzr-fault`: a load into the zero register reads, and faults on bytes with no
-- permission.
example : ldrXzrFault.Passes := ldrXzrFault_passes
example : ldrXzrFault.initial.step = .dataFault := ldrXzrFault_passes
example : ldrXzrFault.words = [0xf940001f#32] := by decide
example : ldrXzrFault.core.readX .w64 0#5 = 0x2000#64 := by decide
example : load ldrXzrFault.memory 0x2000#64 8 = none := ldrXzrFault_load_none
example : Step ldrXzrFault.initial (ldrXzrFault.expected ldrXzrFault.memory) :=
  Step.iff_step.mpr ldrXzrFault_passes

-- Negative: a load that skipped the access, because the value is discarded, would retire.
example :
    ¬ ({ ldrXzrFault with
          expected := fun memory => .retired ⟨ldrXzrFaultBefore.setPC 0x1004#64, memory⟩ } :
        Litmus).Passes := by
  intro wrong
  exact nomatch wrong.symm.trans ldrXzrFault_passes

-- `ldr-xzr-readable`: the control. With read permission the same load retires, and only the
-- PC changes.
example : ldrXzrReadable.Passes := ldrXzrReadable_passes
example :
    ldrXzrReadable.initial.step = .retired ⟨ldrXzrReadableAfter, ldrXzrReadable.memory⟩ :=
  ldrXzrReadable_passes
example : ldrXzrReadable.words = [0xf940001f#32] := by decide
example : load ldrXzrReadable.memory 0x2000#64 8 = some 0x8877665544332211#64 :=
  ldrXzrReadable_load
example : ldrXzrReadableAfter.sp = 0x0000FFFFFFFFFFF0#64 := by decide
example : ldrXzrReadableAfter.readX .w64 0#5 = 0x0000000000002000#64 := by decide
example : ldrXzrReadableAfter.pc = 0x1004#64 := by decide
example : Step ldrXzrReadable.initial (ldrXzrReadable.expected ldrXzrReadable.memory) :=
  Step.iff_step.mpr ldrXzrReadable_passes

-- Negative: a model that faults on every `LDR XZR` would give `dataFault`.
example : ¬ ({ ldrXzrReadable with expected := fun _ => .dataFault } : Litmus).Passes := by
  intro wrong
  exact nomatch wrong.symm.trans ldrXzrReadable_passes

-- `outcome-sep-fetch-fault`: a misaligned PC gives `fetchFault`, although the four bytes at
-- the PC are mapped and executable.
example : outcomeSepFetchFault.Passes := outcomeSepFetchFault_passes
example : outcomeSepFetchFault.initial.step = .fetchFault := outcomeSepFetchFault_passes
example : outcomeSepFetchFault.words = [0xd503201f#32, 0xd503201f#32] := by decide
example : outcomeSepFetchFault.core.pc = 0x1002#64 := by decide
example : fetchWord outcomeSepFetchFault.memory 0x1002#64 = some 0x201fd503#32 :=
  outcomeSepFetchFault_fetchWord
example : decode 0x201fd503#32 = none := outcomeSepFetchFault_decode_none
example :
    Step outcomeSepFetchFault.initial (outcomeSepFetchFault.expected outcomeSepFetchFault.memory) :=
  Step.iff_step.mpr outcomeSepFetchFault_passes

-- Negative: without the alignment check the step would fetch `0x201fd503` and give
-- `unsupported`.
example :
    ¬ ({ outcomeSepFetchFault with expected := fun _ => .unsupported 0x201fd503#32 } :
        Litmus).Passes := by
  intro wrong
  exact nomatch wrong.symm.trans outcomeSepFetchFault_passes

-- `outcome-sep-data-fault`: a store to bytes that may be read and not written gives
-- `dataFault`.
example : outcomeSepDataFault.Passes := outcomeSepDataFault_passes
example : outcomeSepDataFault.initial.step = .dataFault := outcomeSepDataFault_passes
example : outcomeSepDataFault.words = [0xf9000001#32] := by decide
example : outcomeSepDataFault.core.readX .w64 1#5 = 0x1122334455667788#64 := by decide
example : load outcomeSepDataFault.memory 0x2000#64 8 = some 0xAAAAAAAAAAAAAAAA#64 :=
  outcomeSepDataFault_load
example : store outcomeSepDataFault.memory 0x2000#64 8 0x1122334455667788#64 = none :=
  outcomeSepDataFault_store_none
example :
    Step outcomeSepDataFault.initial (outcomeSepDataFault.expected outcomeSepDataFault.memory) :=
  Step.iff_step.mpr outcomeSepDataFault_passes

-- Negative: a model that ignored the write permission would retire.
example :
    ¬ ({ outcomeSepDataFault with
          expected := fun memory =>
            .retired ⟨outcomeSepDataFaultBefore.setPC 0x1004#64, memory⟩ } :
        Litmus).Passes := by
  intro wrong
  exact nomatch wrong.symm.trans outcomeSepDataFault_passes

-- `outcome-sep-trapped`: BRK gives `trapped` with its immediate.
example : outcomeSepTrapped.Passes := outcomeSepTrapped_passes
example : outcomeSepTrapped.initial.step = .trapped 1000#16 := outcomeSepTrapped_passes
example : outcomeSepTrapped.words = [0xd4207d00#32] := by decide
example : Step outcomeSepTrapped.initial (outcomeSepTrapped.expected outcomeSepTrapped.memory) :=
  Step.iff_step.mpr outcomeSepTrapped_passes

-- Negative: a trap that dropped the immediate would give `trapped 0`.
example : ¬ ({ outcomeSepTrapped with expected := fun _ => .trapped 0#16 } : Litmus).Passes := by
  intro wrong
  exact absurd (Outcome.trapped.inj (wrong.symm.trans outcomeSepTrapped_passes)) (by decide)

-- `outcome-sep-unsupported`: the model makes no claim about an Advanced SIMD word. This is
-- not a claim that the instruction is undefined.
example : outcomeSepUnsupported.Passes := outcomeSepUnsupported_passes
example : outcomeSepUnsupported.initial.step = .unsupported 0x4ea28420#32 :=
  outcomeSepUnsupported_passes
example : outcomeSepUnsupported.words = [0x4ea28420#32] := by decide
example : decode 0x4ea28420#32 = none := by decide
example :
    Step outcomeSepUnsupported.initial
      (outcomeSepUnsupported.expected outcomeSepUnsupported.memory) :=
  Step.iff_step.mpr outcomeSepUnsupported_passes

-- Negative: a fetch that read the four bytes most significant first would give the word
-- `0x2084a24e`.
example :
    ¬ ({ outcomeSepUnsupported with expected := fun _ => .unsupported 0x2084a24e#32 } :
        Litmus).Passes := by
  intro wrong
  exact absurd (Outcome.unsupported.inj (wrong.symm.trans outcomeSepUnsupported_passes))
    (by decide)

-- `outcome-sep`: the four tests pass, and their expected outcomes are pairwise different.
example :
    outcomeSepFetchFault.Passes ∧ outcomeSepDataFault.Passes ∧ outcomeSepTrapped.Passes ∧
      outcomeSepUnsupported.Passes :=
  outcomeSep_passes
example :
    [outcomeSepFetchFault.expected outcomeSepFetchFault.memory,
      outcomeSepDataFault.expected outcomeSepDataFault.memory,
      outcomeSepTrapped.expected outcomeSepTrapped.memory,
      outcomeSepUnsupported.expected outcomeSepUnsupported.memory].Pairwise (· ≠ ·) :=
  outcomeSep_distinct

-- The two forms of the branch offset of B.cond agree, and `B.LT` of `clamp_i32` jumps 16
-- bytes forward.
example (imm19 : BitVec 19) : branchOffset imm19 = Spec.branchOffset imm19 :=
  branchOffset_eq_spec imm19
example : branchOffset 4#19 = 16#64 := by decide

-- The rules agree with the runner, for one decoded instruction and for a whole step. The
-- two statements are written out: an axiom check alone passes whatever a theorem says.
example {instr : Instr} {m : MState} {o : Outcome} : ExecRel instr m o ↔ instr.exec m = o :=
  ExecRel.iff_exec
example {m : MState} {o : Outcome} : Step m o ↔ m.step = o := Step.iff_step

-- One worked example for each rule of `Step`: a misaligned PC, a word that does not decode,
-- the last instruction address, an ADDS that is executed, and `LDRB W0, [SP]` with a stack
-- pointer that is not a multiple of 16.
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
example :
    Step ⟨Step.Examples.loadCore 0x7ff8#64 0x100c#64, Step.Examples.loadMemory⟩
      (.unsupported 0x394003e0#32) :=
  Rel.Examples.step_accepts_ldrb_sp_misaligned

-- Negative: wrong outcomes that the rules of `Step` refuse. At the last instruction address
-- nothing retires; at a misaligned PC nothing is `unsupported`; the ADDS at `0x1000` does
-- not end like the RET two words later; `LDRB W0, [SP, #2048]` with a misaligned stack
-- pointer is not a `dataFault`, although the byte it would load is in no region.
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
example :
    ¬ Step ⟨Step.Examples.loadCore 0x7ff8#64 0x1014#64, Step.Examples.loadMemory⟩ .dataFault :=
  Rel.Examples.step_ldrb_sp_misaligned_unmapped_rejects_dataFault

-- BRK and a store, each as a whole step by the rules of `Step`, on the fourth example
-- memory. A step at `BRK #1000` ends in `trapped` with the immediate. A step at
-- `STR X1, [X0]` with X0 = `0x2000` and X1 = `0x1122334455667788` retires: the eight bytes of
-- X1 are written least significant first, and in the registers only the PC changes.
example :
    Step ⟨Step.Examples.loadCore 0x7ff0#64 0x1000#64, Step.Examples.storeMemory⟩
      (.trapped 1000#16) :=
  Rel.Examples.step_accepts_brk
example :
    Step ⟨((Step.Examples.loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x1122334455667788#64, Step.Examples.storeMemory⟩
      (.retired ⟨(((Step.Examples.loadCore 0x7ff0#64 0x1018#64).writeX .w64 0
        0x2000#64).writeX .w64 1 0x1122334455667788#64).setPC 0x101c#64,
        Image.memory Step.Examples.storeRegions
          ((0x2000, [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]) ::
            Step.Examples.storeImage)⟩) :=
  Rel.Examples.step_accepts_str_x

-- What the memory after that store holds: the stored value at `0x2000`, and the old bytes
-- after it.
example :
    load (Image.memory Step.Examples.storeRegions
        ((0x2000, [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]) ::
          Step.Examples.storeImage)) 0x2000#64 8 = some 0x1122334455667788#64 ∧
      load (Image.memory Step.Examples.storeRegions
        ((0x2000, [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]) ::
          Step.Examples.storeImage)) 0x2008#64 8 = some 0x00ffeeddccbbaa99#64 :=
  Step.Examples.load_after_str_x

-- Negative: a BRK does not retire, with any next state, and does not trap with another
-- immediate; a store to bytes that may only be read does not retire, with any next state;
-- a 32-bit store does not write eight bytes.
example (next : MState) :
    ¬ Step ⟨Step.Examples.loadCore 0x7ff0#64 0x1000#64, Step.Examples.storeMemory⟩
      (.retired next) :=
  Rel.Examples.step_brk_rejects_retired next
example :
    ¬ Step ⟨Step.Examples.loadCore 0x7ff0#64 0x1000#64, Step.Examples.storeMemory⟩
      (.trapped 1001#16) :=
  Rel.Examples.step_brk_rejects_other_imm
example (next : MState) :
    ¬ Step ⟨(Step.Examples.loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x2800#64,
        Step.Examples.storeMemory⟩ (.retired next) :=
  Rel.Examples.step_str_read_only_rejects_retired next
example :
    ¬ Step ⟨((Step.Examples.loadCore 0x7ff0#64 0x101c#64).writeX .w64 0 0x2000#64).writeX .w64 1
        0x1122334455667788#64, Step.Examples.storeMemory⟩
      (.retired ⟨(((Step.Examples.loadCore 0x7ff0#64 0x101c#64).writeX .w64 0
        0x2000#64).writeX .w64 1 0x1122334455667788#64).setPC 0x1020#64,
        Image.memory Step.Examples.storeRegions
          ((0x2000, [0x88, 0x77, 0x66, 0x55, 0x44, 0x33, 0x22, 0x11]) ::
            Step.Examples.storeImage)⟩) :=
  Rel.Examples.step_str_w_rejects_eight_bytes

-- The bridges for ADD (immediate), LDR and STR, written out: the immediate, the offset,
-- the read and the write, each as the runner computes it and as the rules state it.
example (w : Width) (imm12 : BitVec 12) (shift12 : Bool) :
    addSubImmValue w imm12 shift12 = Spec.addSubImmValue w imm12 shift12 :=
  addSubImmValue_eq_spec w imm12 shift12
example (index : IndexMode) (scale : Nat) :
    index.offset scale = Spec.indexOffset (2 ^ scale) index :=
  IndexMode.offset_eq_spec index scale
example (memory : Silmaril.Process.Memory) (address : BitVec 64) (w : Width) :
    loadWidth memory address w =
      (load memory address (w.bits / 8)).map fun value => BitVec.ofNat w.bits value.toNat :=
  loadWidth_eq memory address w
example (memory : Silmaril.Process.Memory) (address : BitVec 64) (w : Width)
    (value : BitVec w.bits) :
    storeWidth memory address w value =
      store memory address (w.bits / 8) (BitVec.ofNat (8 * (w.bits / 8)) value.toNat) :=
  storeWidth_eq memory address w value
example (w : Width) (imm12 : BitVec 12) :
    imm12.setWidth 64 <<< (LoadStoreOp.ldr w).scale =
      BitVec.ofNat 64 (w.bits / 8 * imm12.toNat) :=
  ldr_offset_eq_spec w imm12
example (w : Width) (imm12 : BitVec 12) :
    imm12.setWidth 64 <<< (LoadStoreOp.str w).scale =
      BitVec.ofNat 64 (w.bits / 8 * imm12.toNat) :=
  str_offset_eq_spec w imm12
example : addSubImmValue .w64 1#12 true = 4096#64 := by decide
example : (IndexMode.unsignedOffset 1#12).offset (LoadStoreOp.ldr .w64).scale = 8#64 := by
  decide

-- One word of each of the four instructions, decoded: `BRK #1000`, `ADD X0, SP, #16`,
-- `LDR X1, [X0]` and `STR X1, [X0]`. And `decode` gives a BRK for one word only.
example : decode 0xd4207d00#32 = some (.brk 1000#16) := by decide
example : decode 0x910043e0#32 = some (.addSubImm .w64 .add 0#5 31#5 16#12 false) := by
  decide
example :
    decode 0xf9400001#32 = some (.loadStoreImm (.ldr .w64) 1#5 0#5 (.unsignedOffset 0#12)) := by
  decide
example :
    decode 0xf9000001#32 = some (.loadStoreImm (.str .w64) 1#5 0#5 (.unsignedOffset 0#12)) := by
  decide
example (word : BitVec 32) (imm16 : BitVec 16) :
    decode word = some (.brk imm16) ↔ word = 0b11010100001#11 ++ imm16 ++ 0b00000#5 :=
  decode_eq_brk_iff word imm16

-- ADD (immediate) and LDR, each as a whole step by the rules of `Step`. `ADD X0, SP, #16`
-- with SP = `0x7ff0` gives X0 = `0x8000`: register 31 as the source is the stack pointer.
-- `LDR X1, [X0]` with X0 = `0x2000` loads the eight bytes `11 22 33 44 55 66 77 88`, least
-- significant first.
example :
    Step ⟨Step.Examples.loadCore 0x7ff0#64 0x1004#64, Step.Examples.storeMemory⟩
      (.retired ⟨((Step.Examples.loadCore 0x7ff0#64 0x1004#64).writeX .w64 0
        0x8000#64).setPC 0x1008#64, Step.Examples.storeMemory⟩) :=
  Rel.Examples.step_accepts_add_x0_sp
example :
    Step ⟨(Step.Examples.loadCore 0x7ff0#64 0x100c#64).writeX .w64 0 0x2000#64,
        Step.Examples.storeMemory⟩
      (.retired ⟨(((Step.Examples.loadCore 0x7ff0#64 0x100c#64).writeX .w64 0
        0x2000#64).writeX .w64 1 0x8877665544332211#64).setPC 0x1010#64,
        Step.Examples.storeMemory⟩) :=
  Rel.Examples.step_accepts_ldr_x

-- Negative: register 31 as the source of that ADD is not the zero register (X0 = 16).
example :
    ¬ Step ⟨Step.Examples.loadCore 0x7ff0#64 0x1004#64, Step.Examples.storeMemory⟩
      (.retired ⟨((Step.Examples.loadCore 0x7ff0#64 0x1004#64).writeX .w64 0
        0x10#64).setPC 0x1008#64, Step.Examples.storeMemory⟩) :=
  Rel.Examples.step_add_x0_sp_rejects_zr

-- The statements about the runner for `trapped` and `dataFault`, used on the examples. The
-- runner gives `trapped 1000` at the BRK: a word is fetched, it decodes to `BRK #1000`, and
-- the PC is not the last instruction address.
example :
    (⟨Step.Examples.loadCore 0x7ff0#64 0x1000#64, Step.Examples.storeMemory⟩ : MState).step =
      .trapped 1000#16 :=
  MState.step_eq_trapped_iff.mpr
    ⟨_, Step.Examples.fetch_store_1000, decode_d4207d00, by decide⟩

-- The runner gives `dataFault` at `LDR XZR, [X0]` with X0 = `0x3800`, bytes that may be
-- written and not read: the access that fails is the load of eight bytes there.
example :
    (⟨(Step.Examples.loadCore 0x7ff0#64 0x1014#64).writeX .w64 0 0x3800#64,
        Step.Examples.storeMemory⟩ : MState).step = .dataFault :=
  MState.step_eq_dataFault_iff.mpr ⟨_, _, _, _, _, Step.Examples.fetch_store_1014,
    decode_f940001f, by decide, nofun,
    by simp only [LoadStoreOp.AccessFails, Spec.accessAddress, aarch64_image]; decide⟩

-- And backwards: if the runner gives `dataFault` in that state, the load of eight bytes at
-- `0x3800` failed. The word and the instruction are those of the state, since `fetch` and
-- `decode` are functions.
example
    (h : (⟨(Step.Examples.loadCore 0x7ff0#64 0x1014#64).writeX .w64 0 0x3800#64,
      Step.Examples.storeMemory⟩ : MState).step = .dataFault) :
    load Step.Examples.storeMemory 0x3800#64 8 = none := by
  obtain ⟨_, _, _, _, _, fetched, decoded, -, -, failed⟩ := MState.step_eq_dataFault_iff.mp h
  cases Step.Examples.fetch_store_1014.symm.trans fetched
  cases decode_f940001f.symm.trans decoded
  exact failed

-- The runner gives `dataFault` at `STR X1, [X0]` with X0 = `0x2800`, the region that may be
-- read and not written: the access that fails is the store of the eight bytes of X1.
example :
    (⟨(Step.Examples.loadCore 0x7ff0#64 0x1018#64).writeX .w64 0 0x2800#64,
        Step.Examples.storeMemory⟩ : MState).step = .dataFault :=
  MState.step_eq_dataFault_iff.mpr ⟨_, _, _, _, _, Step.Examples.fetch_store_1018,
    decode_f9000001, by decide, nofun,
    by simp only [LoadStoreOp.AccessFails, Spec.accessAddress, aarch64_image]; decide⟩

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
info: 'Silmaril.Machine.AArch64.addImmSpVsZr_passes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms addImmSpVsZr_passes

/--
info: 'Silmaril.Machine.AArch64.addImmSpVsZrDest_passes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms addImmSpVsZrDest_passes

/--
info: 'Silmaril.Machine.AArch64.addImmSpVsZrShifted_passes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms addImmSpVsZrShifted_passes

/--
info: 'Silmaril.Machine.AArch64.addImmSpVsZrShiftedDest_passes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms addImmSpVsZrShiftedDest_passes

/--
info: 'Silmaril.Machine.AArch64.ldrXzrFault_passes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms ldrXzrFault_passes

/--
info: 'Silmaril.Machine.AArch64.ldrXzrReadable_passes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms ldrXzrReadable_passes

/--
info: 'Silmaril.Machine.AArch64.outcomeSepFetchFault_passes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms outcomeSepFetchFault_passes

/--
info: 'Silmaril.Machine.AArch64.outcomeSepDataFault_passes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms outcomeSepDataFault_passes

/--
info: 'Silmaril.Machine.AArch64.outcomeSepTrapped_passes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms outcomeSepTrapped_passes

/--
info: 'Silmaril.Machine.AArch64.outcomeSepUnsupported_passes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms outcomeSepUnsupported_passes

/--
info: 'Silmaril.Machine.AArch64.outcomeSep_passes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms outcomeSep_passes

/--
info: 'Silmaril.Machine.AArch64.Image.wellFormed_iff' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Image.wellFormed_iff

/--
info: 'Silmaril.Machine.AArch64.fetchWord_installWords' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms fetchWord_installWords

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

/--
info: 'Silmaril.Machine.AArch64.ClampI32.returns' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms ClampI32.returns

/--
info: 'Silmaril.Machine.AArch64.ClampI32.run_min_overflow' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms ClampI32.run_min_overflow

/--
info: 'Silmaril.Machine.AArch64.clampI32_decodes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms clampI32_decodes

/--
info: 'Silmaril.Machine.AArch64.subsCarryPolarity_passes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms subsCarryPolarity_passes

/--
info: 'Silmaril.Machine.AArch64.subsCarryPolarityBorrow_passes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms subsCarryPolarityBorrow_passes

/--
info: 'Silmaril.Machine.AArch64.addWithCarry_eq_spec' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms addWithCarry_eq_spec

/--
info: 'Silmaril.Machine.AArch64.addWithCarry_eq_spec_64' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms addWithCarry_eq_spec_64

/--
info: 'Silmaril.Machine.AArch64.condHolds_eq_spec' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms condHolds_eq_spec

/--
info: 'Silmaril.Machine.AArch64.branchOffset_eq_spec' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms branchOffset_eq_spec

/--
info: 'Silmaril.Machine.AArch64.Strlen.returns' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Strlen.returns

/--
info: 'Silmaril.Machine.AArch64.Strlen.returns_string' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Strlen.returns_string

/--
info: 'Silmaril.Machine.AArch64.Strlen.faults' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Strlen.faults

/--
info: 'Silmaril.Machine.AArch64.strlen_decodes' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms strlen_decodes

/-- info: 'Silmaril.Machine.AArch64.moveWideValue_eq_spec' depends on axioms: [propext] -/
#guard_msgs in
#print axioms moveWideValue_eq_spec

/-- info: 'Silmaril.Machine.AArch64.spAligned_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms spAligned_iff

/--
info: 'Silmaril.Machine.AArch64.decode_loadStoreImm_wellFormed' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms decode_loadStoreImm_wellFormed

/--
info: 'Silmaril.Machine.AArch64.addSubImmValue_eq_spec' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms addSubImmValue_eq_spec

/--
info: 'Silmaril.Machine.AArch64.IndexMode.offset_eq_spec' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms IndexMode.offset_eq_spec

/--
info: 'Silmaril.Machine.AArch64.loadWidth_eq' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms loadWidth_eq

/--
info: 'Silmaril.Machine.AArch64.storeWidth_eq' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms storeWidth_eq
