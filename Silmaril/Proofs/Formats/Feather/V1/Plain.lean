module

public import Silmaril.Formats.Feather.V1.Plain.Defs
import Silmaril.Formats.Feather.V1.Metadata.Thms
import Init.Omega

public section

namespace Silmaril.Proofs.Formats.Feather.V1.Plain

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1 Silmaril.Formats.Feather.V1.Plain

theorem bind_ok {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem ensure_ok {condition : Prop} [Decidable condition] {error : ProfileError} {u : Unit} :
    ensure condition error = .ok u ↔ condition := by
  unfold ensure; split <;> simp_all

theorem checkUtf8_sound {input : KBytes} {array : PrimitiveArray} {start index : Nat}
    {u : Unit}
    (checked : checkUtf8 input array start index = .ok u) : Utf8Wire input array start := by
  simp only [checkUtf8, bind_ok, ensure_ok, exists_const, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at checked
  obtain ⟨first, signed, monotone, text⟩ := checked
  refine ⟨first, fun i h => signed i (by omega), fun i h => monotone i h, ?_⟩
  intro i h valid
  rcases text i h with invalid | ok
  · simp [invalid] at valid
  · exact ok

theorem checkText_sound {input : KBytes} {array : PrimitiveArray} {start index : Nat}
    {u : Unit}
    (checked : checkText input array start index = .ok u) :
    array.type = .utf8 → Utf8Wire input array start := by
  intro isUtf8
  unfold checkText at checked
  rw [ite_eq_left isUtf8] at checked
  exact checkUtf8_sound checked

theorem checkColumn_sound {input : KBytes} {numRows index cursor : Nat}
    {column : Silmaril.Formats.Feather.V1.Column} {cells : List (Option Value)}
    (checked : checkColumn input numRows index cursor column = .ok cells) :
    ColumnWire input numRows cursor column cells := by
  simp only [checkColumn, bind_ok, ensure_ok, exists_const] at checked
  obtain ⟨admittedType, encoding, length, ⟨offset, aligned⟩, total, u, text, nulls, hCells⟩ :=
    checked
  simp only [pure, Except.pure, Except.ok.injEq] at hCells
  exact ⟨admittedType, encoding, length, offset, aligned, total, checkText_sound text,
    hCells.symm, nulls⟩

theorem checkColumns_sound {input : KBytes} {limit numRows : Nat} :
    ∀ {index cursor : Nat} {columns : List Silmaril.Formats.Feather.V1.Column}
      {cells : List (List (Option Value))},
      checkColumns input limit numRows index cursor columns = .ok cells →
      ColumnsWire input numRows cursor columns cells limit := by
  intro index cursor columns
  induction columns generalizing index cursor with
  | nil =>
    intro cells checked
    simp only [checkColumns] at checked
    split at checked
    · cases checked; subst_vars; exact .nil _
    · contradiction
  | cons column columns ih =>
    intro cells checked
    simp only [checkColumns, bind_ok, pure, Except.pure, Except.ok.injEq] at checked
    obtain ⟨first, hFirst, rest, hRest, rfl⟩ := checked
    exact .cons (checkColumn_sound hFirst) (ih hRest)

theorem readPlain_sound {input : KBytes} {framing : LegacyFraming input}
    {observation : Silmaril.Formats.Feather.V2.FlatTable}
    (read : readPlain framing = .ok observation) :
    ∃ table columns, Wire framing table columns observation := by
  simp only [readPlain, bind_ok, ensure_ok, exists_const, pure, Except.pure,
    Except.ok.injEq] at read
  obtain ⟨table, hTable, header, columns, hColumns, rfl⟩ := read
  have hMeta : readTableMetadata framing = .ok table := by
    cases h : readTableMetadata framing <;> simp_all [Except.mapError]
  exact ⟨table, columns, (Metadata.readTableMetadata_ok_iff _ _).mp hMeta, header,
    checkColumns_sound hColumns, rfl, rfl⟩

end Silmaril.Proofs.Formats.Feather.V1.Plain
