module

public import Silmaril.Semantics.SQLite.Relational.Schema.SecondaryLocator.Defs
import Silmaril.Proofs.Semantics.SQLite.Relational.Schema.SecondaryLocator.Recovery

/-! Structural order and value recovery. No file or comparator assumptions. -/

public section

namespace Silmaril.SQLite.Relational.Resolved.SecondaryLocator

variable {L : Language} {t : Table L} {i : Fin t.created.length}

namespace Plan

variable (p : Plan t i)

theorem selected : plan? t i = some p :=
  Proofs.SQLite.Schema.SecondaryLocator.selected p

theorem primary_spec : t.primaryKey? = some p.primary := by
  simp only [Table.primaryKey?, p.clustered]

/-- All explicit terms project to columns in the original order, with
repetitions, effective collations and directions intact. -/
theorem key_spec : t.created[i].terms.columns.map Term.asColumn? = p.key.columns.map some :=
  Proofs.SQLite.Schema.SecondaryLocator.key_spec p

/-- Stable subsequence of the primary key, including metadata. -/
theorem aux_spec : p.aux = p.primary.columns.filter (fun k =>
    ∀ term ∈ p.key.columns, term.value = k.value → nameKey term.collation ≠ nameKey k.collation) := by
  unfold aux
  apply List.filter_congr
  intro k _; simp [identity, List.mem_map]

theorem slot_matches (j : Fin p.primary.columns.length) :
    identity (p.fields.get (p.slot j)) = identity (p.primary.columns.get j) :=
  Proofs.SQLite.Schema.SecondaryLocator.slot_matches p j

theorem slot_injective : Function.Injective p.slot :=
  Proofs.SQLite.Schema.SecondaryLocator.slot_injective p

theorem slot_in_key (j : Fin p.primary.columns.length) :
    (p.slot j).val < p.key.columns.length ↔
      identity (p.primary.columns.get j) ∈ p.key.columns.map identity :=
  Proofs.SQLite.Schema.SecondaryLocator.slot_in_key p j

theorem gather?_none {α : Type} (record : List α) :
    p.gather? record = none ↔ p.fields.length ≠ record.length := by
  simp [gather?]

/-- Gather after projecting one row. Arbitrary same-width records need
independent evidence that the decoded fields are that projection. -/
theorem recover_pk {α : Type} (row : Fin t.width → α) :
    p.gather? (p.fields.map fun k => row k.value) =
      some (p.primary.columns.map fun k => row k.value) :=
  Proofs.SQLite.Schema.SecondaryLocator.recover_pk p row

end Plan

theorem plan?_iff (t : Table L) (i : Fin t.created.length) :
    (plan? t i).isSome ↔ Nonempty (Plan t i) := by
  rw [Option.isSome_iff_exists]
  exact ⟨fun ⟨p, _⟩ => ⟨p⟩, fun ⟨p⟩ => ⟨p, p.selected⟩⟩

end Silmaril.SQLite.Relational.Resolved.SecondaryLocator
