module

public import Silmaril.Formats.Feather.V1.Physical.Defs
import Silmaril.Formats.Feather.V1.Fixed.Thms
import Silmaril.Formats.Feather.V1.Binary.Thms
import Silmaril.Formats.Feather.V1.Metadata.Thms

public section

namespace Silmaril.Proofs.Formats.Feather.V1.Physical

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.Physical

theorem bindOk {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem ensure_ok {condition : Prop} [Decidable condition] {error : ProfileError} {u : Unit} :
    Physical.ensure condition error = .ok u ↔ condition := by
  unfold Physical.ensure; split <;> simp_all

theorem checkColumn_sound {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : Cells}
    (checked : Physical.checkColumn input numRows index cursor column = .ok cells) :
    Physical.ColumnWire input numRows cursor column cells := by
  unfold Physical.checkColumn at checked
  split at checked
  · split at checked
    · rename_i fixedCells read
      cases checked
      exact .fixed (Fixed.checkColumn_sound read)
    · cases checked
  · split at checked
    · split at checked
      · rename_i byteCells read
        cases checked
        exact .variable (Binary.checkColumn_sound read)
      · cases checked
    · cases checked

theorem checkColumns_sound {input : KBytes} {limit numRows : Nat} :
    ∀ {index cursor : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {cells : List Cells},
      Physical.checkColumns input limit numRows index cursor columns = .ok cells →
      Physical.ColumnsWire input numRows cursor columns cells limit := by
  intro index cursor columns
  induction columns generalizing index cursor with
  | nil =>
    intro cells checked
    simp only [Physical.checkColumns] at checked
    split at checked
    · cases checked; subst_vars; exact .nil _
    · contradiction
  | cons column columns ih =>
    intro cells checked
    simp only [Physical.checkColumns, bindOk, pure, Except.pure, Except.ok.injEq] at checked
    obtain ⟨first, hFirst, rest, hRest, rfl⟩ := checked
    exact .cons (checkColumn_sound hFirst) (ih hRest)

theorem readFile_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : List PhysicalColumn} (read : Physical.readFile framing = .ok observation) :
    ∃ table cells, Physical.Wire framing table cells observation := by
  simp only [Physical.readFile, bindOk, ensure_ok, exists_const, pure, Except.pure,
    Except.ok.injEq] at read
  obtain ⟨table, hTable, header, cells, hCells, rfl⟩ := read
  have hMeta : readTableMetadata framing = .ok table := by
    cases h : readTableMetadata framing <;> simp_all [Except.mapError]
  exact ⟨table, cells, (Metadata.readTableMetadata_ok_iff _ _).mp hMeta, header,
    checkColumns_sound hCells, rfl⟩

theorem columns_of_fixed {input : KBytes} {numRows : Nat} :
    ∀ {cursor stop : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {cells : List (List (Option Fixed.Scalar))},
      Fixed.ColumnsWire input numRows cursor columns cells stop →
      Physical.ColumnsWire input numRows cursor columns (cells.map .fixed) stop
  | _, _, _, _, .nil cursor => .nil cursor
  | _, _, _, _, .cons first rest => .cons (.fixed first) (columns_of_fixed rest)

theorem columns_of_binary {input : KBytes} {numRows : Nat} :
    ∀ {cursor stop : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {cells : List (List (Option ByteArray))},
      Binary.ColumnsWire input numRows cursor columns cells stop →
      Physical.ColumnsWire input numRows cursor columns (cells.map .variable) stop
  | _, _, _, _, .nil cursor => .nil cursor
  | _, _, _, _, .cons first rest => .cons (.variable first) (columns_of_binary rest)

theorem of_fixed {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List (List (Option Fixed.Scalar))} {observation : List Fixed.PhysicalColumn}
    (wire : Fixed.Wire framing table cells observation) :
    Physical.Wire framing table (cells.map .fixed) (observation.map PhysicalColumn.ofFixed) :=
  ⟨wire.metadata, wire.headerPadding, columns_of_fixed wire.layout, by
    rw [wire.observed]
    simp [Fixed.physical, Physical.physical, List.zip_map_right, PhysicalColumn.ofFixed]⟩

theorem of_binary {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List (List (Option ByteArray))} {observation : List Binary.PhysicalColumn}
    (wire : Binary.Wire framing table cells observation) :
    Physical.Wire framing table (cells.map .variable)
      (observation.map PhysicalColumn.ofBinary) :=
  ⟨wire.metadata, wire.headerPadding, columns_of_binary wire.layout, by
    rw [wire.observed]
    simp [Binary.physical, Physical.physical, List.zip_map_right, PhysicalColumn.ofBinary]⟩

end Silmaril.Proofs.Formats.Feather.V1.Physical
