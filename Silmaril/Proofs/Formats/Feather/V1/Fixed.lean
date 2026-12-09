module

public import Silmaril.Formats.Feather.V1.Fixed.Defs
import Silmaril.Formats.Feather.V1.Metadata.Thms

public section

namespace Silmaril.Proofs.Formats.Feather.V1.Fixed

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.Fixed

theorem bindOk {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem ensure_ok {condition : Prop} [Decidable condition] {error : ProfileError} {u : Unit} :
    Fixed.ensure condition error = .ok u ↔ condition := by
  unfold Fixed.ensure; split <;> simp_all

theorem checkColumn_sound {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : List (Option Scalar)}
    (checked : Fixed.checkColumn input numRows index cursor column = .ok cells) :
    Fixed.ColumnWire input numRows cursor column cells := by
  simp only [Fixed.checkColumn, bindOk, ensure_ok, exists_const, pure, Except.pure,
    Except.ok.injEq] at checked
  obtain ⟨⟨fixed, encoding, length, offset, aligned, total, nulls⟩, hCells⟩ := checked
  exact ⟨fixed, encoding, length, offset, aligned, total, nulls, hCells.symm⟩

theorem checkColumns_sound {input : KBytes} {limit numRows : Nat} :
    ∀ {index cursor : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {cells : List (List (Option Scalar))},
      Fixed.checkColumns input limit numRows index cursor columns = .ok cells →
      Fixed.ColumnsWire input numRows cursor columns cells limit := by
  intro index cursor columns
  induction columns generalizing index cursor with
  | nil =>
    intro cells checked
    simp only [Fixed.checkColumns] at checked
    split at checked
    · cases checked; subst_vars; exact .nil _
    · contradiction
  | cons column columns ih =>
    intro cells checked
    simp only [Fixed.checkColumns, bindOk, pure, Except.pure, Except.ok.injEq] at checked
    obtain ⟨first, hFirst, rest, hRest, rfl⟩ := checked
    exact .cons (checkColumn_sound hFirst) (ih hRest)

theorem readFile_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : List PhysicalColumn} (read : Fixed.readFile framing = .ok observation) :
    ∃ table cells, Fixed.Wire framing table cells observation := by
  simp only [Fixed.readFile, bindOk, ensure_ok, exists_const, pure, Except.pure,
    Except.ok.injEq] at read
  obtain ⟨table, hTable, header, cells, hCells, rfl⟩ := read
  have hMeta : readTableMetadata framing = .ok table := by
    cases h : readTableMetadata framing <;> simp_all [Except.mapError]
  exact ⟨table, cells, (Metadata.readTableMetadata_ok_iff _ _).mp hMeta, header,
    checkColumns_sound hCells, rfl⟩

/-- For an `int32` column, the adapter sends each fixed-width cell to the cell
of the nullable PLAIN profile. -/
theorem int32_adapter {input : KBytes} {array : PrimitiveArray} {start index : Nat}
    (type : array.type = .int32) :
    (Fixed.cellAt input array start index).bind Scalar.toArrowValue =
      Plain.cellAt input array start index := by
  unfold Fixed.cellAt Plain.cellAt
  rw [type]
  simp only [Plain.int32Cell, Fixed.wordAt, type, Plain.intWidth]
  split <;> rfl

end Silmaril.Proofs.Formats.Feather.V1.Fixed
