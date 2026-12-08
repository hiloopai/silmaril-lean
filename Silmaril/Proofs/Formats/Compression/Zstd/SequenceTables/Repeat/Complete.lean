module

public import Silmaril.Formats.Compression.Zstd.SequenceTables.Repeat.Defs
import Silmaril.Formats.Compression.Zstd.SequenceTables.Thms

public section

/-! Completeness of the stateful sequence-table resolver. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.Complete

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.SequenceTables
open Silmaril.Formats.Compression.Zstd.SequenceTables.Repeat

private theorem mode_ne_three {alphabet : FseTable.Alphabet} {mode : Nat} {used rest : List UInt8}
    {table : Table} (wire : TableWire alphabet mode used rest table) : mode ≠ 3 := by
  cases wire <;> decide

/-- A fresh description or a reuse of the prior table of the same alphabet is
resolved exactly. -/
theorem resolveTable_complete {prior : State} {alphabet : FseTable.Alphabet} {mode : Nat}
    {used rest : List UInt8} {table : Table}
    (wire : SelectionWire prior alphabet mode used rest table) :
    Repeat.resolveTable prior alphabet mode (used ++ rest) = .ok (table, rest) := by
  cases wire with
  | fresh tableWire =>
    have read := SequenceTables.resolveTable_complete tableWire
    simp [Repeat.resolveTable, mode_ne_three tableWire, read, Except.mapError]
  | reuse found => simp [Repeat.resolveTable, found]

/-- The stateful resolver accepts every section of the relation within the
byte and count caps, and proposes exactly the successor of `StateUpdate`. -/
theorem resolve_complete {limits : Limits} {prior next : State} {input : List UInt8}
    {result : Section} (wire : SectionWire prior input result)
    (update : StateUpdate prior result next) (inputFits : input.length ≤ limits.inputBytes)
    (countFits : result.count ≤ limits.sequences) :
    Repeat.resolve limits prior input = .ok (result, next) := by
  have resolved := SequenceTables.resolveUsing_complete (translate := Error.prefix)
    (fun _ _ _ _ _ wire => resolveTable_complete wire) wire inputFits countFits
  have observed := resolve_observation limits prior input
  rw [resolved] at observed
  cases h : Repeat.resolve limits prior input with
  | error e => rw [h] at observed; cases observed
  | ok pair =>
    obtain ⟨found, proposed⟩ := pair
    rw [h] at observed
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at observed
    obtain ⟨rfl, previous⟩ := observed
    have same : proposed = next := by
      apply State.eq_of_previous
      rw [previous]
      cases found with
      | empty =>
        have : next = prior := update
        rw [this]
      | coded count tables stream =>
        have : next.previous = some tables := update
        rw [this]
    rw [same]

end Silmaril.Proofs.Formats.Compression.Zstd.SequenceTables.Repeat.Complete
