module

public import Silmaril.X86.SqliteGetters.Guarded.Stock35401.Field.Defs

public section

namespace Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401

open Silmaril.X86
open Silmaril.X86.SqliteGetters
open Silmaril.X86.SqliteGetters.Guarded.Stock35401

private theorem readPrefix {m : MState} {off wide narrow : Nat} {value : Word}
    (span : ReadSpan m.memory (m.core.read .rdi) off wide value)
    (pos : 0 < wide) (fits : narrow ≤ wide) :
    ReadSpan m.memory (m.core.read .rdi) off narrow value := by
  refine ⟨span.1, by have := span.2.1; omega, ?_⟩
  have held := Silmaril.Process.Memory.readBytes_sub_range span.2.2 (offset := 0) (len := narrow) pos (by omega)
  simp only [Nat.add_zero, List.drop_zero] at held
  rw [Ext.HoldsLE, held]
  congr 1
  refine List.ext_getElem (by simp [Nat.min_eq_left fits]) ?_
  intro i h₁ h₂
  simp [Ext.leBytes, List.getElem_take, List.getElem_ofFn]

private theorem prefixValue {m : MState} {off width : Nat} {raw snapshot : BitVec 32}
    (lhs : ReadSpan m.memory (m.core.read .rdi) off width (raw.setWidth 64))
    (rhs : ReadSpan m.memory (m.core.read .rdi) off width (snapshot.setWidth 64)) :
    raw.setWidth (8 * width) = snapshot.setWidth (8 * width) := by
  have bytes := Option.some.inj (lhs.2.2.symm.trans rhs.2.2)
  have value := congrArg Ext.leValue bytes
  simp only [Ext.leValue_leBytes, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] at value
  simpa only [BitVec.toNat_setWidth, BitVec.toNat_eq] using value

private theorem pinnedSpan (field : FieldQuery) {m : MState} {snapshot : BitVec 32}
    (ready : field.query.Ready m snapshot) (nonNull : m.core.read .rdi ≠ 0) :
    ReadSpan m.memory (m.core.read .rdi) field.offset 4 (snapshot.setWidth 64) := by
  cases field
  · exact ready nonNull
  · exact ready nonNull
  · exact ready
  · exact ready

private theorem prefixFits (field : FieldQuery) (cc : Compiler) :
    field.prefixBytes ≤ field.readBytes cc := by cases cc <;> cases field <;> decide

private theorem readWidthBounds (field : FieldQuery) (cc : Compiler) :
    0 < field.readBytes cc ∧ field.readBytes cc ≤ 4 := by cases cc <;> cases field <;> decide

private theorem observation_eq (field : FieldQuery) {cc : Compiler} {m : MState}
    {raw snapshot : BitVec 32} (readable : field.Readable cc m raw)
    (ready : field.query.Ready m snapshot) :
    field.observe (m.core.read .rdi) raw = field.observe (m.core.read .rdi) snapshot := by
  by_cases guarded : field.nullable = true ∧ m.core.read .rdi = 0
  · simp [FieldQuery.observe, guarded]
  have span : ReadSpan m.memory (m.core.read .rdi) field.offset (field.readBytes cc) (raw.setWidth 64) := by
    unfold FieldQuery.Readable at readable
    split at readable
    · rename_i nullable
      exact readable (fun h => guarded ⟨nullable, h⟩)
    · exact readable
  have narrow := readPrefix span (readWidthBounds field cc).1 (prefixFits field cc)
  have pinned := readPrefix (pinnedSpan field ready span.1) (by decide) (prefixFits field .clang)
  simp [FieldQuery.observe, prefixValue narrow pinned]

private theorem extractByte (snapshot : BitVec 32) {shift mask : Nat}
    (within : shift + 2 ≤ 8) (small : mask < 4) :
    (snapshot.setWidth 8).setWidth 32 >>> shift &&& BitVec.ofNat 32 mask =
      snapshot >>> shift &&& BitVec.ofNat 32 mask := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  by_cases low : i < 2
  · have byte : shift + i < 8 := by omega
    have wide : shift + i < 32 := by omega
    simp [byte, wide, -BitVec.getLsbD_eq_getElem]
  · have bound := lt_of_lt_of_le small (Nat.pow_le_pow_right (n := 2) (i := 2) (by decide) (by omega : 2 ≤ i))
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow bound, Bool.and_false]

private theorem fromBindFlag (snapshot : BitVec 32) :
    ((snapshot >>> 6 &&& 1#32).setWidth 64 : Word) =
      if snapshot &&& 64#32 ≠ 0 then 1 else 0 := by
  change ((snapshot >>> 6 &&& BitVec.twoPow 32 0).setWidth 64 : Word) =
    if snapshot &&& BitVec.twoPow 32 6 ≠ 0 then 1 else 0
  rw [BitVec.and_twoPow, BitVec.and_twoPow]
  simp only [BitVec.getLsbD_ushiftRight, Nat.add_zero]
  cases snapshot.getLsbD 6 <;> decide

private theorem complementMask {w : Nat} (x mask : BitVec w) :
    ~~~x &&& mask = 0#w ↔ x &&& mask = mask := by
  simp only [BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_zero]
  constructor <;> intro h i hi <;> specialize h i hi <;>
    cases hx : x.getLsbD i <;> cases hm : mask.getLsbD i <;> simp_all

private theorem mask16Bits (i : Nat) (hi : i < 16) :
    (0x0401#16).getLsbD i = (0x0401#32).getLsbD i := by
  have wide : i < 32 := by omega
  simp only [BitVec.getLsbD_ofNat, hi, wide, decide_true, Bool.true_and]

private theorem noChangeMask16 (x : BitVec 32) :
    x.setWidth 16 &&& 0x0401#16 = 0x0401#16 ↔ x &&& 0x0401#32 = 0x0401#32 := by
  simp only [BitVec.eq_of_getLsbD_eq_iff, BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
  constructor
  · intro h i hi
    by_cases short : i < 16
    · simpa only [mask16Bits i short, short, decide_true, Bool.true_and] using h i short
    · have pow : 2 ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have bound : 0x0401 < 2 ^ i := lt_of_lt_of_le (by decide) pow
      simp only [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow bound, Bool.and_false]
  · intro h i hi
    have wide : i < 32 := by omega
    simpa only [mask16Bits i hi, hi, decide_true, Bool.true_and] using h i wide

private theorem interpret (field : FieldQuery) (arg : Word) (snapshot : BitVec 32) :
    field.result (field.observe arg snapshot) = field.query.spec arg snapshot := by
  cases field
  · by_cases h : arg = 0#64
    · simp [FieldQuery.observe, FieldQuery.nullable, FieldQuery.result, FieldQuery.query, Query.spec, h]
    · have bits := extractByte snapshot (shift := 6) (mask := 1) (by decide) (by decide)
      simpa [FieldQuery.result, FieldQuery.observe, FieldQuery.nullable, FieldQuery.prefixBytes,
        FieldQuery.query, Query.spec, Layout.readonlyShift, Layout.readonlyMask, h]
        using congrArg (BitVec.setWidth 64) bits
  · by_cases h : arg = 0#64
    · simp [FieldQuery.observe, FieldQuery.nullable, FieldQuery.result, FieldQuery.query, Query.spec, h]
    · have bits := extractByte snapshot (shift := 2) (mask := 3) (by decide) (by decide)
      simpa [FieldQuery.result, FieldQuery.observe, FieldQuery.nullable, FieldQuery.prefixBytes,
        FieldQuery.query, Query.spec, Layout.explainShift, Layout.explainMask, h]
        using congrArg (BitVec.setWidth 64) bits
  · change ((snapshot.setWidth 8).setWidth 32 >>> 6 &&& 1#32).setWidth 64 =
      if snapshot &&& 64#32 ≠ 0 then 1 else 0
    rw [extractByte snapshot (shift := 6) (mask := 1) (by decide) (by decide)]
    exact fromBindFlag snapshot
  · change (if ~~~((snapshot.setWidth 16).setWidth 32) &&& 0x0401#32 = 0 then 1 else 0) =
      (if snapshot &&& 0x0401#32 = 0x0401#32 then 1 else (0 : Word))
    have flag : ~~~((snapshot.setWidth 16).setWidth 32) &&& 0x0401#32 = 0 ↔
        snapshot &&& 0x0401#32 = 0x0401#32 := by
      refine (complementMask _ _).trans ((noChangeMask16 _).symm.trans ?_)
      simpa only [BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32), BitVec.setWidth_eq]
        using noChangeMask16 snapshot
    simp only [flag]

theorem fieldResult (field : FieldQuery) {cc : Compiler} {m : MState}
    {raw snapshot : BitVec 32} (readable : field.Readable cc m raw)
    (ready : field.query.Ready m snapshot) :
    field.result (field.observe (m.core.read .rdi) raw) = field.query.spec (m.core.read .rdi) snapshot := by
  rw [observation_eq field readable ready]
  exact interpret field _ _

private theorem readable_of_ready (field : FieldQuery) (cc : Compiler) {m : MState}
    {snapshot : BitVec 32} (ready : field.query.Ready m snapshot) :
    field.Readable cc m snapshot := by
  unfold FieldQuery.Readable
  split
  · exact fun h => readPrefix (pinnedSpan field ready h) (by decide) (readWidthBounds field cc).2
  · have nonNull : m.core.read .rdi ≠ 0 := by
      rename_i unguarded
      cases field
      · contradiction
      · contradiction
      · exact ready.1
      · exact ready.1
    exact readPrefix (pinnedSpan field ready nonNull) (by decide) (readWidthBounds field cc).2

theorem fieldCorrect (field : FieldQuery) {cc : Compiler} {body : Body}
    (execution : field.Executes cc body) : field.query.Correct cc body := by
  intro bias m exit snapshot mapped abi ready
  have readable := readable_of_ready field cc ready
  rw [← fieldResult field readable ready]
  exact execution mapped abi readable

end Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401
