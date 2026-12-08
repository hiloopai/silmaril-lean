module

public import Silmaril.Formats.Feather.V1.Physical.Defs
import Silmaril.Formats.Feather.V1.Fixed.Thms
import Silmaril.Formats.Feather.V1.Binary.Thms
import Silmaril.Formats.Feather.V1.Category.Thms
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

theorem checkPlainColumn_sound {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : Cells}
    (checked : Physical.checkPlainColumn input numRows index cursor column = .ok cells) :
    Physical.ColumnWire input numRows cursor column cells ∧ cells.kind = .plain := by
  unfold Physical.checkPlainColumn at checked
  split at checked
  · split at checked
    · rename_i fixedCells read
      cases checked
      exact ⟨.fixed (Fixed.checkColumn_sound read), rfl⟩
    · cases checked
  · split at checked
    · split at checked
      · rename_i byteCells read
        cases checked
        exact ⟨.variable (Binary.checkColumn_sound read), rfl⟩
      · cases checked
    · cases checked

theorem checkColumn_sound {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {kind : Category.Kind} {cells : Cells}
    (checked : Physical.checkColumn input numRows index cursor column kind = .ok cells) :
    Physical.ColumnWire input numRows cursor column cells ∧ cells.kind = kind := by
  cases kind with
  | plain => exact checkPlainColumn_sound checked
  | category metadata =>
    simp only [Physical.checkColumn] at checked
    split at checked
    · rename_i labels read
      cases checked
      exact ⟨.category (Category.checkCategoryColumn_sound read), rfl⟩
    · cases checked
  | temporal metadata =>
    simp only [Physical.checkColumn] at checked
    split at checked
    · rename_i written
      split at checked
      · rename_i fixedCells read
        cases checked
        exact ⟨.temporal written.1 written.2 (Fixed.checkColumn_sound read), rfl⟩
      · cases checked
    · cases checked

theorem checkColumns_sound {input : KBytes} {limit numRows : Nat} :
    ∀ {index cursor : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {kinds : List Category.Kind} {cells : List Cells},
      Physical.checkColumns input limit numRows index cursor columns kinds = .ok cells →
      Physical.ColumnsWire input numRows cursor columns cells limit ∧
        cells.map Cells.kind = kinds := by
  intro index cursor columns
  induction columns generalizing index cursor with
  | nil =>
    intro kinds cells checked
    cases kinds with
    | nil =>
      simp only [Physical.checkColumns] at checked
      split at checked
      · cases checked; subst_vars; exact ⟨.nil _, rfl⟩
      · contradiction
    | cons kind kinds => simp [Physical.checkColumns] at checked
  | cons column columns ih =>
    intro kinds cells checked
    cases kinds with
    | nil => simp [Physical.checkColumns] at checked
    | cons kind kinds =>
      simp only [Physical.checkColumns, bindOk, pure, Except.pure, Except.ok.injEq] at checked
      obtain ⟨first, hFirst, rest, hRest, rfl⟩ := checked
      obtain ⟨wire, hKind⟩ := checkColumn_sound hFirst
      obtain ⟨restWire, hKinds⟩ := ih hRest
      refine ⟨.cons wire ?_, by simp [hKind, hKinds]⟩
      rw [hKind]; exact restWire

theorem readFile_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : List PhysicalColumn} (read : Physical.readFile framing = .ok observation) :
    ∃ table cells, Physical.Wire framing table cells observation := by
  simp only [Physical.readFile, bindOk, ensure_ok, exists_const, pure, Except.pure,
    Except.ok.injEq] at read
  obtain ⟨⟨table, kinds⟩, hMeta, header, cells, hCells, rfl⟩ := read
  have hRead : Category.readMetadata framing = .ok (table, kinds) := by
    cases h : Category.readMetadata framing <;> simp_all [Except.mapError]
  obtain ⟨layout, hKinds⟩ := checkColumns_sound hCells
  refine ⟨table, cells, ?_, header, layout, rfl⟩
  rw [hKinds]
  exact Category.readMetadata_sound hRead

theorem columns_of_fixed {input : KBytes} {numRows : Nat} :
    ∀ {cursor stop : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {cells : List (List (Option Fixed.Scalar))},
      Fixed.ColumnsWire input numRows cursor columns cells stop →
      Physical.ColumnsWire input numRows cursor columns (cells.map .fixed) stop ∧
        (cells.map Cells.fixed).map Cells.kind = columns.map fun _ => .plain
  | _, _, _, _, .nil cursor => ⟨.nil cursor, rfl⟩
  | _, _, _, _, .cons first rest =>
    have ⟨wire, kinds⟩ := columns_of_fixed rest
    ⟨.cons (.fixed first) wire, by simpa [Cells.kind] using kinds⟩

theorem columns_of_binary {input : KBytes} {numRows : Nat} :
    ∀ {cursor stop : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {cells : List (List (Option ByteArray))},
      Binary.ColumnsWire input numRows cursor columns cells stop →
      Physical.ColumnsWire input numRows cursor columns (cells.map .variable) stop ∧
        (cells.map Cells.variable).map Cells.kind = columns.map fun _ => .plain
  | _, _, _, _, .nil cursor => ⟨.nil cursor, rfl⟩
  | _, _, _, _, .cons first rest =>
    have ⟨wire, kinds⟩ := columns_of_binary rest
    ⟨.cons (.variable first) wire, by simpa [Cells.kind] using kinds⟩

theorem of_fixed {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List (List (Option Fixed.Scalar))} {observation : List Fixed.PhysicalColumn}
    (wire : Fixed.Wire framing table cells observation) :
    Physical.Wire framing table (cells.map .fixed) (observation.map PhysicalColumn.ofFixed) := by
  obtain ⟨layout, kinds⟩ := columns_of_fixed wire.layout
  refine ⟨?_, wire.headerPadding, layout, ?_⟩
  · rw [kinds]; exact Category.metadata_of_plain wire.metadata
  · rw [wire.observed]
    simp [Fixed.physical, Physical.physical, List.zip_map_right, PhysicalColumn.ofFixed]

theorem of_binary {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {cells : List (List (Option ByteArray))} {observation : List Binary.PhysicalColumn}
    (wire : Binary.Wire framing table cells observation) :
    Physical.Wire framing table (cells.map .variable)
      (observation.map PhysicalColumn.ofBinary) := by
  obtain ⟨layout, kinds⟩ := columns_of_binary wire.layout
  refine ⟨?_, wire.headerPadding, layout, ?_⟩
  · rw [kinds]; exact Category.metadata_of_plain wire.metadata
  · rw [wire.observed]
    simp [Binary.physical, Physical.physical, List.zip_map_right, PhysicalColumn.ofBinary]

/-- A PLAIN `int32` or `utf8` column of the CATEGORY profile is a fixed-width
or variable-width physical column. -/
theorem column_of_plain {input : KBytes} {numRows start : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {labels : List (Option Value)}
    (wire : Plain.ColumnWire input numRows start column labels) :
    ∃ cells, Physical.ColumnWire input numRows start column cells ∧ cells.kind = .plain := by
  have admitted := wire.admittedType
  cases type : column.values.type <;> simp [Plain.admitted, type] at admitted
  · exact ⟨_, .fixed ⟨by simp [Fixed.fixedWidth, type], wire.encoding, wire.length, wire.offset,
      wire.aligned, wire.totalBytes, wire.nullCount, rfl⟩, rfl⟩
  · obtain ⟨offsets, text⟩ := Binary.of_utf8 type (wire.utf8 type)
    exact ⟨_, .variable ⟨by simp [Binary.variableWidth, Binary.offsetWidth, type],
      wire.encoding, wire.length, wire.offset, wire.aligned, wire.totalBytes, offsets, text,
      wire.nullCount, rfl⟩, rfl⟩

theorem columns_of_category {input : KBytes} {numRows : Nat} :
    ∀ {cursor stop : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {kinds : List Category.Kind} {labels : List (List (Option Value))},
      Category.ColumnsWire input numRows cursor columns kinds labels stop →
      ∃ cells, Physical.ColumnsWire input numRows cursor columns cells stop ∧
        cells.map Cells.kind = kinds
  | _, _, _, _, _, .nil cursor => ⟨[], .nil cursor, rfl⟩
  | _, _, _, _, _, .cons (column := column) (kind := kind) first rest => by
    obtain ⟨cells, wire, kinds⟩ := columns_of_category rest
    obtain ⟨head, headWire, headKind⟩ : ∃ head,
        Physical.ColumnWire input numRows _ column head ∧ head.kind = kind := by
      cases kind with
      | plain => exact column_of_plain first
      | category metadata => exact ⟨_, .category first, rfl⟩
      | temporal metadata => exact first.elim
    refine ⟨head :: cells, .cons headWire ?_, by simp [headKind, kinds]⟩
    rw [headKind]; exact wire

theorem of_category {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Category.Kind} {labels : List (List (Option Value))}
    {observation : Silmaril.Formats.Feather.V2.FlatTable}
    (wire : Category.Wire framing table kinds labels observation) :
    ∃ cells, cells.map Cells.kind = kinds ∧
      Physical.Wire framing table cells (Physical.physical table.columns cells) := by
  obtain ⟨cells, layout, hKinds⟩ := columns_of_category wire.layout
  refine ⟨cells, hKinds, ?_, wire.headerPadding, layout, rfl⟩
  rw [hKinds]; exact wire.metadata

theorem not_fixed_and_variable {type : ValueType} (fixed : Fixed.fixedWidth type = true)
    (variableType : Binary.variableWidth type = true) : False := by
  cases type <;> simp_all [Fixed.fixedWidth, Binary.variableWidth, Binary.offsetWidth]

/-- At a fixed position, a column and its kind determine its cells. -/
theorem columnWire_unique {input : KBytes} {numRows start : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells cells' : Cells}
    (wire : Physical.ColumnWire input numRows start column cells)
    (wire' : Physical.ColumnWire input numRows start column cells')
    (kind : cells.kind = cells'.kind) : cells = cells' := by
  cases wire with
  | fixed first =>
    cases wire' with
    | fixed second => rw [first.cells, second.cells]
    | «variable» second => exact (not_fixed_and_variable first.fixed second.variableType).elim
    | category _ => simp [Cells.kind] at kind
    | temporal _ _ _ => simp [Cells.kind] at kind
  | «variable» first =>
    cases wire' with
    | fixed second => exact (not_fixed_and_variable second.fixed first.variableType).elim
    | «variable» second => rw [first.cells, second.cells]
    | category _ => simp [Cells.kind] at kind
    | temporal _ _ _ => simp [Cells.kind] at kind
  | category first =>
    cases wire' with
    | category second =>
      simp only [Cells.kind, Category.Kind.category.injEq] at kind
      subst kind; rfl
    | _ => simp [Cells.kind] at kind
  | temporal type written first =>
    cases wire' with
    | temporal type' written' second =>
      simp only [Cells.kind, Category.Kind.temporal.injEq] at kind
      subst kind
      rw [first.cells, second.cells]
    | _ => simp [Cells.kind] at kind

/-- For given columns and kinds, the layout determines the cells. -/
theorem columnsWire_unique {input : KBytes} {numRows : Nat} :
    ∀ {cursor stop stop' : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {cells cells' : List Cells},
      Physical.ColumnsWire input numRows cursor columns cells stop →
      Physical.ColumnsWire input numRows cursor columns cells' stop' →
      cells.map Cells.kind = cells'.map Cells.kind → cells = cells'
  | _, _, _, _, _, _, .nil _, .nil _, _ => rfl
  | _, _, _, _, _, _, .cons first rest, .cons first' rest', kinds => by
    simp only [List.map_cons, List.cons.injEq] at kinds
    have head := columnWire_unique first first' kinds.1
    subst head
    rw [columnsWire_unique rest rest' kinds.2]

/-- For a fixed framing, the mixed physical relation is functional: the bytes
determine the table, the tagged cells and the physical columns. -/
theorem wire_unique {input : KBytes} {framing : LegacyFraming input} {table table' : Table}
    {cells cells' : List Cells} {observation observation' : List PhysicalColumn}
    (wire : Physical.Wire framing table cells observation)
    (wire' : Physical.Wire framing table' cells' observation') :
    table = table' ∧ cells = cells' ∧ observation = observation' := by
  obtain ⟨tables, kinds⟩ := Category.MetadataAt.unique wire.metadata wire'.metadata
  subst tables
  have layout := wire'.layout
  have same := columnsWire_unique wire.layout layout kinds
  subst same
  exact ⟨rfl, rfl, wire.observed.trans wire'.observed.symm⟩

end Silmaril.Proofs.Formats.Feather.V1.Physical
