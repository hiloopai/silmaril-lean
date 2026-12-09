module

public import Silmaril.Formats.Compression.Zstd.FseTable.NCount.Defs
import Silmaril.Formats.Compression.Zstd.FseTable.Thms
import Init.Omega

public section

/-! Completeness of the normalized-count reader: a prefix of the relation that
fits the reader's caps (`Prefix.Valid`) is read exactly, and its table is
built. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.FseTable.NCount.Complete

open Silmaril.Formats.Compression (LSBReader)
open Silmaril.Formats.Compression.Zstd.FseTable
open Silmaril.Formats.Compression.Zstd.FseTable.NCount
open Silmaril.Formats.Compression.Zstd.FseTable.NCount.Internal

private theorem readBit_total {first last : LSBReader} {bit : Bool}
    (success : first.readBit = some (bit, last)) : last.totalRead = first.totalRead + 1 := by
  unfold LSBReader.readBit at success
  by_cases h : first.count = 0
  · simp only [h, ↓reduceIte] at success
    split at success
    · cases success
    · cases success
      simp only [LSBReader.refill]
      split <;> rfl
  · simp only [h, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at success
    obtain ⟨_, rfl⟩ := success
    rfl

private theorem readBits_total {first last : LSBReader} {bits value : Nat}
    (success : first.readBits bits = some (value, last)) :
    last.totalRead = first.totalRead + bits := by
  induction bits generalizing first last value with
  | zero => cases success; rfl
  | succ bits ih =>
    cases head : first.readBit with
    | none => simp [LSBReader.readBits, head] at success
    | some pair =>
      obtain ⟨bit, middle⟩ := pair
      cases tail : middle.readBits bits with
      | none => simp [LSBReader.readBits, head, tail] at success
      | some pair =>
        obtain ⟨decoded, next⟩ := pair
        simp only [LSBReader.readBits, head, tail] at success
        cases success
        rw [ih tail, readBit_total head]
        omega

private theorem readField_complete {cap bits value : Nat} {first last : LSBReader}
    (read : first.readBits bits = some (value, last)) (budget : last.totalRead ≤ 8 * cap) :
    readField cap first bits = .ok (value, last) := by
  have total := readBits_total read
  have fits : ¬ 8 * cap < first.totalRead + bits := by omega
  simp [readField, fits, read]

private theorem weight_total {remaining : Nat} {first last : LSBReader} {weight : Int}
    (wire : WeightWire remaining first weight last) : first.totalRead ≤ last.totalRead := by
  cases wire with
  | short read _ => have := readBits_total read; omega
  | long read _ extra => have := readBits_total read; have := readBits_total extra; omega

private theorem weight_complete {cap remaining : Nat} {first last : LSBReader} {weight : Int}
    (wire : WeightWire remaining first weight last) (budget : last.totalRead ≤ 8 * cap) :
    readWeight cap remaining first = .ok (weight, last) := by
  cases wire with
  | short read short =>
    simp [readWeight, readField_complete read budget, short, bind, Except.bind]
  | long read long extra =>
    have middle := readBits_total extra
    have first' := readField_complete (cap := cap) read (by omega)
    have notShort : ¬ _ < cutoff remaining := Nat.not_lt.mpr long
    simp [readWeight, first', notShort, readField_complete extra budget, bind, Except.bind,
      pure, Except.pure]

private theorem zeros_total {first last : LSBReader} {count : Nat}
    (wire : ZeroRunWire first count last) : first.totalRead ≤ last.totalRead := by
  induction wire with
  | stop read _ => have := readBits_total read; omega
  | more read _ ih => have := readBits_total read; omega

private theorem zeros_complete {cap : Nat} {first last : LSBReader} {count : Nat}
    (wire : ZeroRunWire first count last) (budget : last.totalRead ≤ 8 * cap) :
    ∀ {fuel available : Nat}, count ≤ available → count < 3 * fuel →
      readZeros cap fuel available first = .ok (count, last) := by
  induction wire with
  | @stop first last count read short =>
    intro fuel available fits fuelFits
    cases fuel with
    | zero => omega
    | succ fuel =>
      have notMore : ¬ count = 3 := by omega
      simp [readZeros, readField_complete read budget, Nat.not_lt.mpr fits, notMore, bind,
        Except.bind]
  | @more first middle last count read rest ih =>
    intro fuel available fits fuelFits
    cases fuel with
    | zero => omega
    | succ fuel =>
      have inner := ih budget (fuel := fuel) (available := available - 3) (by omega) (by omega)
      have restTotal := zeros_total rest
      have first' := readField_complete (cap := cap) read (by omega)
      have room : ¬ available < 3 := by omega
      simp [readZeros, first', room, inner, bind, Except.bind, pure, Except.pure]

private theorem counts_total {remaining : Nat} {first last : LSBReader} {weights : List Int}
    (wire : CountsWire remaining first weights last) : first.totalRead ≤ last.totalRead := by
  induction wire with
  | done => exact Nat.le_refl _
  | nonzero _ weightWire _ _ _ ih => have := weight_total weightWire; omega
  | zeros _ weightWire zeroWire _ ih =>
    have := weight_total weightWire; have := zeros_total zeroWire; omega

private theorem counts_complete {cap : Nat} {remaining : Nat} {first last : LSBReader}
    {weights : List Int} (wire : CountsWire remaining first weights last)
    (budget : last.totalRead ≤ 8 * cap) :
    ∀ {fuel available : Nat}, weights.length ≤ available → weights.length ≤ fuel →
      readCounts cap fuel available remaining first = .ok (weights, last) := by
  induction wire with
  | done cursor =>
    intro fuel available _ _
    cases fuel <;> rfl
  | @nonzero remaining first middle last weight weights positive weightWire nonzero fits rest ih =>
    intro fuel available lengthFits fuelFits
    obtain ⟨remaining, rfl⟩ : ∃ r, remaining = r + 1 := ⟨remaining - 1, by omega⟩
    cases fuel with
    | zero => simp at fuelFits
    | succ fuel =>
      cases available with
      | zero => simp at lengthFits
      | succ available =>
        have restTotal := counts_total rest
        have readW := weight_complete (cap := cap) weightWire (by omega)
        have inner := ih budget (fuel := fuel) (available := available)
          (by simp at lengthFits; omega) (by simp at fuelFits; omega)
        have massOk : ¬ remaining + 1 < slots weight := by omega
        simp [readCounts, readW, massOk, nonzero, inner, bind, Except.bind, pure, Except.pure]
  | @zeros remaining count first afterZero middle last weights positive weightWire zeroWire rest
      ih =>
    intro fuel available lengthFits fuelFits
    obtain ⟨remaining, rfl⟩ : ∃ r, remaining = r + 1 := ⟨remaining - 1, by omega⟩
    simp only [List.length_cons, List.length_append, List.length_replicate] at lengthFits fuelFits
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases available with
      | zero => omega
      | succ available =>
        have restTotal := counts_total rest
        have zerosTotal := zeros_total zeroWire
        have readW := weight_complete (cap := cap) weightWire (by omega)
        have readZ := zeros_complete (cap := cap) zeroWire (by omega)
          (fuel := available + 1) (available := available) (by omega) (by omega)
        have inner := ih budget (fuel := fuel) (available := available - count)
          (by omega) (by omega)
        have massOk : ¬ remaining + 1 < slots 0 := by simp [slots]
        simp [readCounts, readW, massOk, readZ, inner, bind, Except.bind, pure, Except.pure]

/-- Completeness of `read`: a prefix of the relation within the reader's
byte, accuracy-log and symbol caps (`Prefix.Valid`) is read exactly. -/
theorem read_complete {limits : NCount.Limits} {input : List UInt8} {result : Prefix}
    (valid : result.Valid limits input) : NCount.read limits input = .ok result := by
  obtain ⟨⟨used, afterLog, final, _, _, bytesEq, logRead, counts, restEq, bitsEq⟩,
    ⟨minLog, maxLog, symbols, _, active, _⟩, _, bitsFit, expected⟩ := valid
  have countsTotal := counts_total counts
  have logTotal := readBits_total logRead
  have budget : final.totalRead ≤ 8 * limits.byteCap := by omega
  have readLog := readField_complete (cap := limits.byteCap) logRead (by simp at logTotal; omega)
  have logEq : result.distribution.log - 5 + 5 = result.distribution.log := by omega
  have readC := counts_complete counts budget (fuel := limits.table.symbolCap)
    (available := limits.table.symbolCap) symbols symbols
  have sizeEq : 2 ^ (result.distribution.log - 5 + 5) = result.distribution.size := by
    rw [logEq]; rfl
  obtain ⟨⟨log, weights⟩, bits, bytes, rest⟩ := result
  simp only at logEq sizeEq expected readC restEq bitsEq bytesEq active maxLog readLog
  subst restEq bitsEq bytesEq
  have logFits' : ¬ limits.table.logCap < log := by omega
  have readC' : readCounts limits.byteCap limits.table.symbolCap limits.table.symbolCap (2 ^ log)
      afterLog = .ok (weights, final) := readC
  simp only [NCount.read, readLog, bind, Except.bind, logEq, logFits', ite_false, readC']
  cases h : limits.expectedSymbols with
  | none => simp [Nat.not_lt.mpr active, pure, Except.pure]
  | some count =>
    have same : weights.length = count := expected count h
    simp [Nat.not_lt.mpr active, same, pure, Except.pure]

/-- Completeness of `readTable`: the prefix is read and its table built. -/
theorem readTable_complete {limits : NCount.Limits} {input : List UInt8} {result : Prefix}
    {table : Table} (valid : result.Valid limits input)
    (wire : TableWire result.distribution table) (formed : table.WellFormed result.distribution) :
    readTable limits input = .ok (result, table) := by
  have built := Silmaril.Formats.Compression.Zstd.FseTable.build_complete valid.2.1 wire formed
  simp [readTable, read_complete valid, built, bind, Except.bind, Except.mapError, pure,
    Except.pure]

end Silmaril.Proofs.Formats.Compression.Zstd.FseTable.NCount.Complete
