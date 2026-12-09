module

public import Silmaril.Formats.Feather.V2.Wide.Defs

public section

/-! The widened Feather V2 carrier: `widen` is injective, `narrow?` is its
partial inverse, and the codec-parametric reader transports. -/

namespace Silmaril.Proofs.Formats.Feather.V2.Wide

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V2
open Silmaril.Formats.Feather.V2.Wide (widenType widenValue widenField widenRow widen widenFlat
  narrowType narrowValue narrowField narrowCell narrowRow narrow?)

theorem narrowType_widen (type : FieldType) : narrowType (widenType type) = some type := by
  cases type <;> rfl

theorem narrowValue_widen (value : Value) :
    narrowValue (widenValue value) = some value := by
  cases value <;> rfl

theorem narrowField_widen (field : Field) : narrowField (widenField field) = some field := by
  simp [narrowField, widenField, narrowType_widen]

theorem narrowCell_widen (cell : Option Value) :
    narrowCell (cell.map widenValue) = some cell := by
  cases cell <;> simp [narrowCell, narrowValue_widen]

theorem narrowRow_widen (row : Row) : narrowRow (widenRow row) = some row := by
  induction row with
  | nil => rfl
  | cons cell row ih =>
    simp only [narrowRow, widenRow, List.map_cons, List.mapM_cons] at ih ⊢
    simp [narrowCell_widen, ih]

private theorem mapM_map_inverse {α β : Type} {f : α → β} {g : β → Option α}
    (inverse : ∀ a, g (f a) = some a) (list : List α) : (list.map f).mapM g = some list := by
  induction list with
  | nil => rfl
  | cons a list ih => simp [List.mapM_cons, inverse, ih]

theorem narrow?_widen (table : AbstractTable) : narrow? (widen table) = some table := by
  have batch : ∀ batch : List Row, (batch.map widenRow).mapM narrowRow = some batch :=
    mapM_map_inverse narrowRow_widen
  simp [narrow?, widen, mapM_map_inverse narrowField_widen, mapM_map_inverse batch]

theorem widenType_of_narrow {wide : Wide.Type'} {type : FieldType}
    (narrow : narrowType wide = some type) : widenType type = wide := by
  cases wide <;> simp [narrowType] at narrow <;> subst narrow <;> rfl

theorem widenValue_of_narrow {wide : Wide.Value} {value : Value}
    (narrow : narrowValue wide = some value) : widenValue value = wide := by
  cases wide <;> simp [narrowValue] at narrow <;> subst narrow <;> rfl

theorem widenField_of_narrow {wide : Wide.Field} {field : Field}
    (narrow : narrowField wide = some field) : widenField field = wide := by
  obtain ⟨name, nullable, type⟩ := wide
  simp only [narrowField, Option.map_eq_some_iff] at narrow
  obtain ⟨type', h, rfl⟩ := narrow
  simp [widenField, widenType_of_narrow h]

theorem widenCell_of_narrow {wide : Option Wide.Value} {cell : Option Value}
    (narrow : narrowCell wide = some cell) : cell.map widenValue = wide := by
  cases wide with
  | none => simp [narrowCell] at narrow; subst narrow; rfl
  | some value =>
    simp only [narrowCell, Option.map_eq_some_iff] at narrow
    obtain ⟨value', h, rfl⟩ := narrow
    simp [widenValue_of_narrow h]

private theorem map_of_mapM {α β : Type} {f : α → β} {g : β → Option α}
    (inverse : ∀ {b a}, g b = some a → f a = b) :
    ∀ {wide : List β} {list : List α}, wide.mapM g = some list → list.map f = wide
  | [], list, h => by simp at h; subst h; rfl
  | b :: wide, list, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, rest, hrest, rfl⟩ := h
    simp [inverse ha, map_of_mapM inverse hrest]

theorem widenRow_of_narrow {wide : Wide.Row} {row : Row}
    (narrow : narrowRow wide = some row) : widenRow row = wide :=
  map_of_mapM widenCell_of_narrow narrow

theorem widen_of_narrow? {wide : Wide.Table} {table : AbstractTable}
    (narrow : narrow? wide = some table) : widen table = wide := by
  obtain ⟨fields, batches⟩ := wide
  simp only [narrow?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at narrow
  obtain ⟨fields', hf, batches', hb, rfl⟩ := narrow
  have batch : ∀ {wide : List Wide.Row} {batch : List Row},
      wide.mapM narrowRow = some batch → batch.map widenRow = wide :=
    map_of_mapM widenRow_of_narrow
  simp [widen, map_of_mapM widenField_of_narrow hf, map_of_mapM batch hb]

theorem widen_injective {table table' : AbstractTable} (same : widen table = widen table') :
    table = table' := by
  have h := narrow?_widen table
  rw [same, narrow?_widen] at h
  exact (Option.some.inj h).symm

theorem flatten_widen (table : AbstractTable) :
    (widen table).flatten = widenFlat table.flatten := by
  simp [Wide.Table.flatten, widen, widenFlat, AbstractTable.flatten, List.map_flatten]

theorem rel_iff {rel : KBytes → AbstractTable → Prop} {input : KBytes} {wide : Wide.Table} :
    Wide.Rel rel input wide ↔ ∃ table, narrow? wide = some table ∧ rel input table := by
  constructor
  · rintro ⟨table, holds, rfl⟩
    exact ⟨table, narrow?_widen table, holds⟩
  · rintro ⟨table, narrow, holds⟩
    exact ⟨table, holds, widen_of_narrow? narrow⟩

theorem readFileWith_eq {collection : List Mixed.CheckedRecordCodec}
    {observation : ObservationLimits} {input : KBytes} {wide : Wide.Table}
    {slots : List (Option Nat)} :
    Wide.readFileWith collection observation input = .ok (wide, slots) ↔
      ∃ table, Mixed.readFileWith collection observation input = .ok (table, slots) ∧
        widen table = wide := by
  unfold Wide.readFileWith
  cases Mixed.readFileWith collection observation input with
  | error e => simp [Except.map]
  | ok pair =>
    obtain ⟨table, slots'⟩ := pair
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨table, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, rfl⟩; exact ⟨rfl, rfl⟩

end Silmaril.Proofs.Formats.Feather.V2.Wide
