module

public import Silmaril.Formats.Sqlite.Record.Row.Thms
public import Silmaril.Formats.Sqlite.Record.Stream.Thms

/-! Checked UTF-8 local writing and replay of the existing stream format. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.Record

theorem Wire.RecordSnapshot.wellFormed (s : Wire.RecordSnapshot) : s.value.WellFormed := by
  rw [Parsed.WellFormed, s.source_eq]
  exact s.accepted

theorem Parsed.deparse_eq_bytes {r : Parsed} (h : r.WellFormed) :
    r.deparse = (Blob.bytes r).data.toList :=
  deparse_of_parse h

namespace Row

/-- Preserve the distinction between choosing a spelling and reading all spellings.
Admission checks the actual byte budget and decodes the writer's candidate. -/
def write? (limit : Nat) (xs : List Value) : Option (Snapshot (values? .utf8)) := do
  let data := (← Write.localWithLimit? limit xs).toByteArray
  if h : data.size ≤ limit ∧ values? .utf8 data = some xs then
    return ⟨data, xs, h.2⟩
  else none

theorem write?_spec {limit : Nat} {xs : List Value} {s : Snapshot (values? .utf8)}
    (h : write? limit xs = some s) : s.data.size ≤ limit ∧ s.value = xs := by
  simp only [write?, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h <;> cases h; exact ⟨‹_ ∧ _›.1, rfl⟩

theorem write?_read {limit : Nat} {xs : List Value} {s : Snapshot (values? .utf8)}
    (h : write? limit xs = some s) : Sources.Reads (values? .utf8) s xs :=
  (Sources.reads_iff _ _).mpr (s.accepted.trans (congrArg some (write?_spec h).2))

end Row
end Silmaril.Formats.Sqlite.Record
