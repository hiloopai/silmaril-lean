module

public import Silmaril.Formats.Compression.Zstd.SequenceTables.Defs
import Silmaril.Formats.Compression.Zstd.LiteralBlock.Thms
import Silmaril.Formats.Compression.Zstd.FseTable.Thms
import Silmaril.Formats.Compression.Zstd.FseTable.NCount.Thms

public section

/-! Completeness of sequence-table resolution: every table description and
section prefix of the relation is resolved exactly, within the byte and
sequence-count caps. -/

namespace Silmaril.Proofs.Formats.Compression.Zstd.SequenceTables.Complete

open Silmaril.Formats.Compression.Zstd
open Silmaril.Formats.Compression.Zstd.SequenceTables

/-- Predefined, RLE and transmitted (FSE-compressed) descriptions are read
exactly, leaving the suffix. -/
theorem resolveTable_complete {alphabet : FseTable.Alphabet} {mode : Nat}
    {used rest : List UInt8} {table : Table} (wire : TableWire alphabet mode used rest table) :
    resolveTable alphabet mode (used ++ rest) = .ok (table, rest) := by
  cases wire with
  | predefined valid tableWire formed =>
    have selected := FseTable.selectPredefined_complete (input := rest) valid tableWire
      formed
    simp [resolveTable, selected, bind, Except.bind, Except.mapError, pure, Except.pure]
  | rle small => simp [resolveTable, small]
  | transmitted restEq _ valid tableWire formed =>
    have read := FseTable.NCount.readTable_complete valid tableWire formed
    simp [resolveTable, read, restEq, bind, Except.bind, Except.mapError, pure, Except.pure]

/-- The generic section resolver accepts every layout of the relation whose
bytes fit `limits.inputBytes` and whose count fits `limits.sequences`, given
a table reader complete for the table relation. -/
theorem resolveUsing_complete {ε : Type} {translate : Error → ε}
    {readTable : FseTable.Alphabet → Nat → List UInt8 → Except ε (Table × List UInt8)}
    {relation : TableRelation}
    (tables : ∀ alphabet mode used rest table, relation alphabet mode used rest table →
      readTable alphabet mode (used ++ rest) = .ok (table, rest))
    {limits : Limits} {input : List UInt8} {result : Section}
    (layout : SectionLayout relation input result) (inputFits : input.length ≤ limits.inputBytes)
    (countFits : result.count ≤ limits.sequences) :
    resolveUsing translate readTable limits input = .ok result := by
  have dropped : input.drop limits.inputBytes = [] := List.drop_eq_nil_of_le inputFits
  cases layout with
  | empty count =>
    have counted := LiteralBlock.readSequenceCount_complete count []
    simp only [List.append_nil] at counted
    simp [resolveUsing, dropped, counted, Except.mapError, bind, Except.bind, pure, Except.pure]
  | @coded encoded ll ofc ml stream mode count found count' positive reserved llWire ofWire
      mlWire nonempty =>
    have counted := LiteralBlock.readSequenceCount_complete count'
      (mode :: (ll ++ ofc ++ ml ++ stream))
    have shape : encoded ++ [mode] ++ ll ++ ofc ++ ml ++ stream =
        encoded ++ mode :: (ll ++ (ofc ++ (ml ++ stream))) := by simp
    have llRead := tables _ _ _ _ _ llWire
    have ofRead := tables _ _ _ _ _ ofWire
    have mlRead := tables _ _ _ _ _ mlWire
    have notZero : count ≠ 0 := by omega
    have countFits' : ¬ limits.sequences < count := by simpa [Section.count] using countFits
    have reserved' : ¬ mode.toNat % 4 ≠ 0 := by simpa using reserved
    rw [shape] at dropped ⊢
    simp only [List.append_assoc] at counted llRead
    simp [resolveUsing, dropped, counted, countFits', notZero, reserved', llRead, ofRead, mlRead,
      nonempty, Except.mapError, bind, Except.bind, pure, Except.pure]

private theorem layout_of_wire {input : List UInt8} {result : Section}
    (wire : SectionWire input result) : SectionLayout TableWire input result := by
  cases wire with
  | empty count => exact .empty count
  | coded count positive reserved ll ofc ml nonempty =>
    exact .coded count positive reserved ll ofc ml nonempty

/-- The standalone resolver accepts every section of the relation within its
byte and count caps. Repeat mode needs `Repeat.resolve`. -/
theorem resolve_complete {limits : Limits} {input : List UInt8} {result : Section}
    (wire : SectionWire input result) (inputFits : input.length ≤ limits.inputBytes)
    (countFits : result.count ≤ limits.sequences) :
    resolve limits input = .ok result :=
  resolveUsing_complete (fun _ _ _ _ _ wire => resolveTable_complete wire) (layout_of_wire wire)
    inputFits countFits

end Silmaril.Proofs.Formats.Compression.Zstd.SequenceTables.Complete
