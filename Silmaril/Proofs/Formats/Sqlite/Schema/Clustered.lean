module

public import Silmaril.Formats.Sqlite.Schema.Clustered.Defs

public section
namespace Silmaril.Proofs.Formats.Sqlite.Schema.Clustered

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Schema.Clustered

theorem wf {n : Names} (h : n.Valid) : n.table.WF where
  names := h.2.2
  types := fun _ => trivial
  supplied := ⟨(0 : Fin 3), rfl⟩
  ranked := ⟨fun _ => 0, fun _ => .supplied _⟩
  layout := .clustered _ (fun _ _ => rfl)

theorem restore_iff (xs : List Value) (r : Row) :
    restore? xs = some r ↔ xs = r.physical := by
  constructor
  · intro h
    unfold restore? at h
    split at h
    · contradiction
    next hw =>
      have width : xs.length = 3 := by simpa using hw
      obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp width
      have he : projection.declaredValues [x, y, z] = [(2, x),(0, y),(1, z)] := rfl
      rw [he] at h
      split at h <;> grind [Row.physical, Row.tail]
  · rintro rfl
    rcases r with ⟨a, v, b⟩
    cases v <;> rfl

theorem row_iff (entry : BTree.Wire.Tree.Entry) (r : Row) :
    row? entry = some r ↔ ∃ raw values,
      entry = .indexRecord raw ∧ Record.decode? .utf8 (Bytes.ofList raw) = some values ∧
      values.toList = r.physical := by
  cases entry <;> simp [row?, Option.bind_eq_some_iff, restore_iff]

theorem strict_iff (rows : List Row) :
    (rows.map Row.key).Pairwise (· < ·) ↔ OrderedKeys rows ∧ UniqueKeys rows := by
  unfold OrderedKeys UniqueKeys
  rw [List.nodup_iff_pairwise_ne]
  constructor
  · exact fun h => ⟨h.imp le_of_lt, h.imp ne_of_lt⟩
  · rintro ⟨hl, hn⟩
    exact (hl.and hn).imp fun h => lt_of_le_of_ne h.1 h.2

end Silmaril.Proofs.Formats.Sqlite.Schema.Clustered
