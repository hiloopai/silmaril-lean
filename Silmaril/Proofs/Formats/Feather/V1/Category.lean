module

public import Silmaril.Formats.Feather.V1.Category.Defs
import Silmaril.Formats.Feather.V1.FlatBuffers.Thms
import Silmaril.Formats.Feather.V1.Metadata.Thms
import Silmaril.Proofs.Formats.Feather.V1.FlatBuffers
import Silmaril.Proofs.Formats.Feather.V1.Metadata
import Silmaril.Proofs.Formats.Feather.V1.Plain
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V1.Category

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
open Silmaril.Formats.Feather.V1.FlatBuffers Silmaril.Formats.Feather.V1.Category
open Silmaril.Proofs.Formats.Feather.V1.FlatBuffers (bind_ok pure_ok)

theorem requireSome_ok {α : Type} {value : Option α} {a : α} :
    requireSome value = .ok a ↔ value = some a := by
  cases value <;> simp [requireSome]

theorem checkCode_ok {condition : Bool} {error : Silmaril.Formats.Feather.V1.Error} {u : Unit} :
    checkCode condition error = .ok u ↔ condition = true := by
  cases condition <;> simp [checkCode]

theorem readCategory_sound {bytes : KBytes} {position : Nat} {metadata : Levels}
    (read : readCategory bytes position = .ok metadata) :
    ∃ table, table.start = position ∧ TableAt bytes table ∧ CategoryTable bytes table metadata := by
  simp only [readCategory, bind_ok, requireSome_ok, checkCode_ok, decide_eq_true_eq] at read
  obtain ⟨table, hTable, u, hShape, levelsRef, hRef, levelsPosition, hSome, levels, hLevels,
    code, hCode, u', hLe, hResult⟩ := read
  obtain ⟨rfl, wire⟩ := (readFBTable_ok_iff _ _ _).mp hTable
  have hStop := wire.objectBounds.2
  simp only [pure_ok] at hResult
  subst hResult hSome
  refine ⟨table, rfl, wire, Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mp hShape,
    ⟨levelsPosition, (reference_ok_iff _ _ _ _).mp hRef,
      (Metadata.readPrimitiveArray_ok_iff _ _ _).mp hLevels⟩,
    ⟨code, (scalar_ok_iff _ _ _ _ _ hStop).mp hCode, hLe, rfl⟩⟩

theorem readTimeUnit_sound {bytes : KBytes} {table : FBTable} {unit : Nat}
    (wire : TableAt bytes table) (read : readTimeUnit bytes table = .ok unit) :
    ScalarField bytes table 0 1 unit ∧ unit ≤ 3 := by
  simp only [readTimeUnit, bind_ok, checkCode_ok, decide_eq_true_eq, pure_ok] at read
  obtain ⟨unit', hUnit, u, hLe, rfl⟩ := read
  exact ⟨(scalar_ok_iff _ _ _ _ _ wire.objectBounds.2).mp hUnit, hLe⟩

theorem readTemporalTable_sound {bytes : KBytes} {table : FBTable} {tag : Nat}
    {metadata : Temporal} (wire : TableAt bytes table)
    (read : readTemporalTable bytes table tag = .ok metadata) :
    metadata.tag = tag ∧ TemporalTable bytes table metadata := by
  unfold readTemporalTable at read
  split at read
  · simp only [bind_ok, pure_ok] at read
    obtain ⟨u, hShape, unit, hUnit, timezone, hTimezone, rfl⟩ := read
    obtain ⟨field, bound⟩ := readTimeUnit_sound wire hUnit
    exact ⟨rfl, Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mp hShape, field, bound,
      (optionalString_ok_iff _ _ _ _).mp hTimezone⟩
  · simp only [bind_ok, pure_ok] at read
    obtain ⟨u, hShape, rfl⟩ := read
    exact ⟨rfl, Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mp hShape⟩
  · simp only [bind_ok, pure_ok] at read
    obtain ⟨u, hShape, unit, hUnit, rfl⟩ := read
    obtain ⟨field, bound⟩ := readTimeUnit_sound wire hUnit
    exact ⟨rfl, Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mp hShape, field, bound⟩
  · cases read

theorem readTemporalUnion_sound {bytes : KBytes} {table : FBTable} {tag : Nat} {kind : Kind}
    (field : ScalarField bytes table 2 1 tag)
    (read : readTemporalUnion bytes table tag = .ok kind) :
    UnionWire bytes table kind := by
  simp only [readTemporalUnion, bind_ok, checkCode_ok, decide_eq_true_eq, requireSome_ok,
    pure_ok] at read
  obtain ⟨u, _, ref, hRef, position, rfl, member, hMember, metadata, hMetadata, rfl⟩ := read
  obtain ⟨rfl, memberWire⟩ := (readFBTable_ok_iff _ _ _).mp hMember
  obtain ⟨tagEq, fields⟩ := readTemporalTable_sound memberWire hMetadata
  exact ⟨tagEq ▸ field, member.start, (reference_ok_iff _ _ _ _).mp hRef, member, rfl,
    memberWire, fields⟩

theorem readUnion_sound {bytes : KBytes} {table : FBTable} {kind : Kind}
    (wire : TableAt bytes table) (read : readUnion bytes table = .ok kind) :
    UnionWire bytes table kind := by
  have hStop := wire.objectBounds.2
  unfold readUnion at read
  split at read
  · contradiction
  · rename_i hSlot
    cases h : absent bytes table 3 with
    | error _ => simp [h, Except.map] at read
    | ok u =>
      simp only [h, Except.map, Except.ok.injEq] at read
      subst read
      have slot2 := (slot_ok_iff _ _ _ _ _).mp hSlot
      exact ⟨.default slot2, (absent_ok_iff _ _ _).mp (by cases u; exact h)⟩
  · unfold readTaggedUnion at read
    simp only [bind_ok] at read
    obtain ⟨tag, hTag, read⟩ := read
    have field := (scalar_ok_iff _ _ _ _ _ hStop).mp hTag
    split at read
    · rename_i zero
      subst zero
      cases h : absent bytes table 3 with
      | error _ => simp [h, Except.map] at read
      | ok u =>
        simp only [h, Except.map, Except.ok.injEq] at read
        subst read
        exact ⟨field, (absent_ok_iff _ _ _).mp (by cases u; exact h)⟩
    · split at read
      · simp only [readCategoryUnion, bind_ok, checkCode_ok, decide_eq_true_eq, requireSome_ok,
          pure_ok] at read
        obtain ⟨tag', hTag', u, rfl, ref, hRef, position, rfl, metadata, hMetadata, rfl⟩ := read
        obtain ⟨category, start, categoryWire, fields⟩ := readCategory_sound hMetadata
        exact ⟨(scalar_ok_iff _ _ _ _ _ hStop).mp hTag', position,
          (reference_ok_iff _ _ _ _).mp hRef, category, start, categoryWire, fields⟩
      · exact readTemporalUnion_sound field read

theorem readColumnKind_sound {bytes : KBytes} {position : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {kind : Kind}
    (read : readColumnKind bytes position = .ok (column, kind)) :
    ColumnAt bytes position column kind := by
  simp only [readColumnKind, bind_ok, requireSome_ok, pure_ok] at read
  obtain ⟨table, hTable, u, hShape, readKind, hKind, ref, hRef, valuesPosition, rfl, name, hName,
    values, hValues, user, hUser, hResult⟩ := read
  obtain ⟨rfl, wire⟩ := (readFBTable_ok_iff _ _ _).mp hTable
  simp only [Prod.mk.injEq] at hResult
  obtain ⟨rfl, rfl⟩ := hResult
  exact ⟨table, rfl, wire, Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mp hShape,
    readUnion_sound wire hKind,
    ⟨valuesPosition, (reference_ok_iff _ _ _ _).mp hRef,
      (Metadata.readPrimitiveArray_ok_iff _ _ _).mp hValues⟩,
    (optionalString_ok_iff _ _ _ _).mp hName, (optionalString_ok_iff _ _ _ _).mp hUser⟩

theorem readColumnKinds_sound (bytes : KBytes) (first : Nat) :
    ∀ count index pairs, readColumnKinds bytes first index count = .ok pairs →
      pairs.length = count ∧ ∀ k (h : k < pairs.length), ∃ target,
        UOffset bytes (first + 4 * (index + k)) target ∧
          ColumnAt bytes target pairs[k].1 pairs[k].2 := by
  intro count
  induction count with
  | zero =>
    intro index pairs read
    simp only [readColumnKinds, Except.ok.injEq] at read
    subst read; exact ⟨rfl, fun k h => absurd h (Nat.not_lt_zero _)⟩
  | succ count ih =>
    intro index pairs read
    simp only [readColumnKinds, bind_ok, pure_ok] at read
    obtain ⟨target, hTarget, ⟨column, kind⟩, hColumn, rest, hRest, rfl⟩ := read
    obtain ⟨hLength, hElems⟩ := ih (index + 1) rest hRest
    refine ⟨by simp [hLength], ?_⟩
    intro k hk
    cases k with
    | zero =>
      refine ⟨target, ?_, readColumnKind_sound hColumn⟩
      have : first + 4 * (index + 0) = first + index * 4 := by omega
      rw [this]; exact (target_ok_iff _ _ _).mp hTarget
    | succ k =>
      obtain ⟨target', hTarget', hColumn'⟩ := hElems k (by simp at hk; omega)
      refine ⟨target', ?_, by simpa using hColumn'⟩
      have : first + 4 * (index + (k + 1)) = first + 4 * (index + 1 + k) := by omega
      rw [this]; exact hTarget'

theorem readMetadata_sound {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Kind} (read : readMetadata framing = .ok (table, kinds)) :
    Category.MetadataAt framing table kinds := by
  simp only [readMetadata, bind_ok, checkCode_ok, decide_eq_true_eq, pure_ok] at read
  obtain ⟨root, hRoot, fb, hTable, u, hShape, version, hVersion, u', hSupported,
    ⟨first, count⟩, hVector, description, hDescription, numRows, hNumRows, pairs, hPairs,
    metadata, hMetadata, hResult⟩ := read
  obtain ⟨rfl, wire⟩ := (readFBTable_ok_iff _ _ _).mp hTable
  have hStop := wire.objectBounds.2
  simp only [Prod.mk.injEq] at hResult
  obtain ⟨rfl, rfl⟩ := hResult
  obtain ⟨hLength, hElems⟩ := readColumnKinds_sound _ _ _ _ _ hPairs
  refine ⟨fb, (target_ok_iff _ _ _).mp hRoot, wire,
    Proofs.Formats.Feather.V1.Metadata.tableShape_ok_iff.mp hShape,
    (signedScalar_ok_iff _ _ _ _ _ hStop).mp hVersion, hSupported, ⟨first, ?_, ?_⟩,
    (optionalString_ok_iff _ _ _ _).mp hDescription,
    (signedScalar_ok_iff _ _ _ _ _ hStop).mp hNumRows,
    (optionalString_ok_iff _ _ _ _).mp hMetadata⟩
  · simp only [List.length_map, hLength]; exact (vector_ok_iff _ _ _ _ _ _).mp hVector
  · refine ⟨by simp, ?_⟩
    intro k h h'
    obtain ⟨target, hTarget, hColumn⟩ := hElems k (by simpa using h)
    exact ⟨target, by simpa using hTarget, by simpa using hColumn⟩

theorem bindOk {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem pureOk {ε α : Type} {a b : α} : ((pure a : Except ε α) = .ok b) ↔ a = b := by
  simp [pure, Except.pure]

theorem ensure_ok {condition : Prop} [Decidable condition] {error : ProfileError} {u : Unit} :
    Category.ensure condition error = .ok u ↔ condition := by
  unfold Category.ensure; split <;> simp_all

theorem mapError_ok {ε ε' α : Type} {x : Except ε α} {f : ε → ε'} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

theorem checkCategoryColumn_sound {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {metadata : Levels}
    {cells : List (Option Value)}
    (checked : checkCategoryColumn input numRows index cursor column metadata = .ok cells) :
    CategoryColumnWire input numRows cursor column metadata cells := by
  simp only [checkCategoryColumn, bindOk, ensure_ok, mapError_ok, exists_const,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_true_eq, pureOk] at checked
  obtain ⟨⟨type, encoding, length, offset, aligned, total, nulls⟩, indices,
    ⟨levelsType, levelsEncoding, levelsNulls, levelsOffset, levelsTotal⟩, u, utf8, hCells⟩ :=
    checked
  refine ⟨type, encoding, length, offset, aligned, total, nulls, ?_, levelsType, levelsEncoding,
    levelsNulls, levelsOffset, levelsTotal,
    Proofs.Formats.Feather.V1.Plain.checkUtf8_sound utf8, hCells.symm⟩
  intro i h valid
  rcases indices i h with invalid | ok
  · simp [invalid] at valid
  · exact ok

theorem checkColumnKind_sound {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {kind : Kind} {cells : List (Option Value)}
    (checked : checkColumnKind input numRows index cursor column kind = .ok cells) :
    Category.ColumnWire input numRows cursor column kind cells := by
  cases kind with
  | plain =>
    exact Proofs.Formats.Feather.V1.Plain.checkColumn_sound (mapError_ok.mp checked)
  | category metadata => exact checkCategoryColumn_sound checked
  | temporal metadata => cases checked

theorem checkColumns_sound {input : KBytes} {limit numRows : Nat} :
    ∀ {index cursor : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {kinds : List Kind} {cells : List (List (Option Value))},
      Category.checkColumns input limit numRows index cursor columns kinds = .ok cells →
      Category.ColumnsWire input numRows cursor columns kinds cells limit := by
  intro index cursor columns
  induction columns generalizing index cursor with
  | nil =>
    intro kinds cells checked
    cases kinds with
    | nil =>
      simp only [Category.checkColumns] at checked
      split at checked
      · cases checked; subst_vars; exact .nil _
      · contradiction
    | cons _ _ => simp [Category.checkColumns] at checked
  | cons column columns ih =>
    intro kinds cells checked
    cases kinds with
    | nil => simp [Category.checkColumns] at checked
    | cons kind kinds =>
      simp only [Category.checkColumns, bindOk, pureOk] at checked
      obtain ⟨first, hFirst, rest, hRest, rfl⟩ := checked
      exact .cons (checkColumnKind_sound hFirst) (ih hRest)

theorem readFile_sound {input : KBytes} {framing : LegacyFraming input} {table : Table}
    {kinds : List Kind} {observation : Silmaril.Formats.Feather.V2.FlatTable}
    (read : Category.readFile framing = .ok (table, kinds, observation)) :
    ∃ columns, Category.Wire framing table kinds columns observation := by
  simp only [Category.readFile, bindOk, mapError_ok, ensure_ok, exists_const, pureOk] at read
  obtain ⟨⟨table', kinds'⟩, hMeta, header, columns, hColumns, hResult⟩ := read
  simp only [Prod.mk.injEq] at hResult
  obtain ⟨rfl, rfl, rfl⟩ := hResult
  exact ⟨columns, readMetadata_sound hMeta, header, checkColumns_sound hColumns, rfl, rfl⟩

/-! ## The union tag and the union value agree -/

theorem slotEntry_unique {bytes : KBytes} {table : FBTable} {index first second : Nat}
    (left : SlotEntry bytes table index first) (right : SlotEntry bytes table index second) :
    first = second := by
  rcases left with ⟨outside, rfl⟩ | ⟨inside, read⟩ <;>
    rcases right with ⟨outside', rfl⟩ | ⟨inside', read'⟩
  · rfl
  · omega
  · omega
  · rw [read] at read'; exact Option.some.inj read'

theorem slotAt_unique {bytes : KBytes} {table : FBTable} {index width : Nat}
    {first second : Option Nat} (left : SlotAt bytes table index width first)
    (right : SlotAt bytes table index width second) : first = second := by
  cases left with
  | absent entry =>
    cases right with
    | absent _ => rfl
    | present entry' four _ _ => have := slotEntry_unique entry entry'; omega
  | present entry four _ _ =>
    cases right with
    | absent entry' => have := slotEntry_unique entry entry'; omega
    | present entry' _ _ _ => rw [slotEntry_unique entry entry']

theorem slotAt_width {bytes : KBytes} {table : FBTable} {index width width' : Nat}
    (absent : SlotAt bytes table index width none) : SlotAt bytes table index width' none := by
  cases absent with
  | absent entry => exact .absent entry

theorem scalarField_unique {bytes : KBytes} {table : FBTable} {index width first second : Nat}
    (left : ScalarField bytes table index width first)
    (right : ScalarField bytes table index width second) : first = second := by
  cases left with
  | default slot =>
    cases right with
    | default _ => rfl
    | stored slot' => cases slotAt_unique slot slot'
  | stored slot =>
    cases right with
    | default slot' => cases slotAt_unique slot slot'
    | stored slot' => cases slotAt_unique slot slot'; rfl

/-- A `plain` column has no union value. -/
theorem plain_no_value {bytes : KBytes} {table : FBTable}
    (wire : UnionWire bytes table .plain) {position : Nat} :
    ¬ RefField bytes table 3 (some position) := by
  intro ref
  cases ref with
  | present slot _ => cases slotAt_unique wire.2 slot

/-- A stored or elided `NONE` tag together with a present union value has no
kind at all: no `UnionWire` case applies. -/
theorem none_tag_with_value {bytes : KBytes} {table : FBTable}
    (tag : ScalarField bytes table 2 1 0) {position : Nat}
    (value : RefField bytes table 3 (some position)) (kind : Kind) :
    ¬ UnionWire bytes table kind := by
  cases kind with
  | plain => exact fun wire => plain_no_value wire value
  | category metadata =>
    intro wire
    have := scalarField_unique tag wire.1
    omega
  | temporal metadata =>
    intro wire
    have := scalarField_unique tag wire.1
    cases metadata <;> simp [Temporal.tag] at this

/-- A `CategoryMetadata` tag without a union value has no kind. -/
theorem category_tag_without_value {bytes : KBytes} {table : FBTable}
    (tag : ScalarField bytes table 2 1 1) (missing : RefField bytes table 3 none)
    (kind : Kind) : ¬ UnionWire bytes table kind := by
  cases kind with
  | plain =>
    intro wire
    have := scalarField_unique tag wire.1
    omega
  | category metadata =>
    intro wire
    obtain ⟨_, position, ref, _⟩ := wire
    cases missing with
    | absent slot =>
      cases ref with
      | present slot' _ => cases slotAt_unique slot slot'
  | temporal metadata =>
    intro wire
    obtain ⟨_, position, ref, _⟩ := wire
    cases missing with
    | absent slot =>
      cases ref with
      | present slot' _ => cases slotAt_unique slot slot'

end Silmaril.Proofs.Formats.Feather.V1.Category
