module

public import Silmaril.Formats.Compression.Zstd.Sequence.Defs
import Silmaril.Proofs.Formats.Compression.Zstd.Sequence.Contracts
import Silmaril.Proofs.Formats.Compression.Zstd.Sequence.Unique
import Init.Omega

public section

/-! Completeness of bounded sequence execution: every run of the relation is
executed to exactly its bytes and repeat offsets, when the prior history fits
the window, the prior repeat offsets are valid and the output fits the
capacity. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.Sequence.Complete

open Silmaril.Formats.Compression.Zstd.Sequence
open Silmaril.Formats.Compression.Zstd.Sequence.Internal

theorem resolve_complete {offsets next : RepeatOffsets} {literalLength value distance : Nat}
    (wire : OffsetWire offsets literalLength value distance next) :
    resolve offsets literalLength value = some (distance, next) := by
  cases wire with
  | first positive => simp [resolve, Nat.pos_iff_ne_zero.mp positive]
  | second positive => simp [resolve, Nat.pos_iff_ne_zero.mp positive]
  | third positive => simp [resolve, Nat.pos_iff_ne_zero.mp positive]
  | zeroFirst => simp [resolve]
  | zeroSecond => simp [resolve]
  | zeroThird => simp [resolve]
  | explicit n value => simp [resolve]

/-- One step of the relation is executed, appending exactly its bytes. The
copy may overlap the bytes it produces. -/
theorem step_complete {window remaining : Nat} {history : Array UInt8} {literals : List UInt8}
    {offsets next : RepeatOffsets} {command : Command} {bytes suffix : List UInt8}
    (wire : StepWire window command history.toList literals offsets bytes suffix next)
    (budget : command.outputLength ≤ remaining) :
    ∃ written, step window remaining history literals offsets command =
        .ok (written, suffix, next) ∧ written.toList = history.toList ++ bytes := by
  obtain ⟨taken, matched, distance, split, takenLength, offset, positive, inWindow, available,
    minMatch, matchedLength, matching, rfl⟩ := wire
  have takeEq : literals.take command.literalLength = taken := by
    rw [split, ← takenLength, List.take_left]
  have dropEq : literals.drop command.literalLength = suffix := by
    rw [split, ← takenLength, List.drop_left]
  have available' : distance ≤ history.size + taken.length := by
    simpa [Array.length_toList] using available
  have available'' : distance ≤ (history ++ taken.toArray).size := by simpa using available'
  obtain ⟨copied, shape, copiedLength, copyWire⟩ :=
    Proofs.Formats.Compression.Zstd.Sequence.copy_sound positive command.matchLength
      (history ++ taken.toArray) available''
  have sameMatch : copied = matched :=
    Proofs.Formats.Compression.Zstd.Sequence.Unique.match_unique (by simpa using copyWire)
      matching (copiedLength.trans matchedLength.symm)
  subst sameMatch
  refine ⟨copy distance positive command.matchLength (history ++ taken.toArray) available'', ?_,
    by simpa [List.append_assoc] using shape⟩
  have notShort : ¬ command.matchLength < 3 := Nat.not_lt.mpr minMatch
  have notOver : ¬ remaining < command.outputLength := Nat.not_lt.mpr budget
  have notOutside : ¬ window ≤ distance := Nat.not_le.mpr inWindow
  have availableLit : distance ≤ history.size + command.literalLength := takenLength ▸ available'
  simp only [step, notShort, notOver, List.splitAt_eq, takeEq, dropEq, takenLength,
    resolve_complete offset, ite_false, ne_eq, not_true_eq_false, positive, ↓reduceDIte,
    notOutside, availableLit, bind, Except.bind, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw]

/-- A run of the relation is executed within the remaining budget. -/
theorem run_complete {window : Nat} {commands : List Command} {historyBytes literals : List UInt8}
    {offsets next : RepeatOffsets} {emitted suffix : List UInt8}
    (wire : Runs window commands historyBytes literals offsets emitted suffix next) :
    ∀ {remaining : Nat} {history : Array UInt8}, history.toList = historyBytes →
      (commands.map Command.outputLength).sum ≤ remaining →
      ∃ written, run window commands remaining history literals offsets =
          .ok (written, suffix, next) ∧ written.toList = historyBytes ++ emitted := by
  induction wire with
  | nil history literals offsets =>
    intro remaining array shape _
    exact ⟨array, rfl, by simp [shape]⟩
  | @cons command commands history literals bytes tail rest suffix offsets middle next one _ ih =>
    intro remaining array shape fits
    simp only [List.map_cons, List.sum_cons] at fits
    obtain ⟨written, stepped, writtenShape⟩ :=
      step_complete (remaining := remaining) (shape ▸ one) (by omega)
    obtain ⟨final, ran, finalShape⟩ :=
      ih (remaining := remaining - command.outputLength) (history := written)
        (by rw [writtenShape, shape]) (by omega)
    refine ⟨final, ?_, by rw [finalShape, List.append_assoc]⟩
    simp [run, stepped, ran, bind, Except.bind]

/-- Bounded execution accepts every run of the relation whose prior history
fits the window, whose prior repeat offsets are valid and whose output fits
the capacity, with exactly its bytes and offsets. -/
theorem execute_complete {limits : Limits} {history : Array UInt8} {literals : List UInt8}
    {offsets next : RepeatOffsets} {commands : List Command} {emitted suffix : List UInt8}
    (wire : Runs limits.window commands history.toList literals offsets emitted suffix next)
    (historyFits : history.size ≤ limits.window) (valid : offsets.Valid)
    (outputFits : (emitted ++ suffix).length ≤ limits.capacity) :
    execute limits history literals offsets commands = .ok ⟨emitted ++ suffix, next⟩ := by
  obtain ⟨_, _, emittedLength, _⟩ :=
    Proofs.Formats.Compression.Zstd.Sequence.runs_account wire valid
  simp only [List.length_append] at outputFits
  obtain ⟨written, ran, shape⟩ := run_complete wire (remaining := limits.capacity) rfl
    (by omega)
  have writtenSize : written.size = history.size + emitted.length := by
    simpa only [Array.length_toList, List.length_append] using congrArg List.length shape
  have newBytes : written.toList.drop history.size = emitted := by
    rw [shape, ← Array.length_toList, List.drop_left]
  have notLong : ¬ limits.window < history.size := Nat.not_lt.mpr historyFits
  have suffixFits : ¬ limits.capacity - (written.size - history.size) < suffix.length := by
    rw [writtenSize]; omega
  simp [execute, notLong, valid, ran, suffixFits, newBytes, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Formats.Compression.Zstd.Sequence.Complete
