module

public import Silmaril.Semantics.SQLite.Relational.Schema.TriggerBinding.Defs

public section

namespace Silmaril.Proofs.SQLite.Schema.TriggerBinding

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.Resolved
open Silmaril.SQLite.Relational.Resolved.TriggerBinding

variable {L : Language} {r : Relations L}

theorem lookup?_iff (t : Target r) (hu : Function.Injective fun j => nameKey (columnName t j))
    (c : String) (j : Fin t.width) :
    lookup? t c = some j ↔ nameKey (columnName t j) = nameKey c := by
  have sound {k} (h : lookup? t c = some k) : nameKey (columnName t k) = nameKey c := by
    unfold lookup? at h
    simpa using List.find?_some h
  refine ⟨sound, fun matchName => ?_⟩
  cases h : lookup? t c with
  | none =>
    simp [lookup?] at h
    exact (h j matchName).elim
  | some k =>
    have : k = j := hu ((sound h).trans matchName.symm)
    rw [this]

theorem image?_iff {event : TriggerEvent} (q : Option String) (im : Image event) :
    image? event q = some im ↔ q.map nameKey = some (nameKey (qualifier im)) := by
  have different : nameKey "old" ≠ nameKey "new" := by decide +kernel
  cases im <;> simp only [image?, qualifier] <;> split <;> simp_all
  grind

theorem schemaWF {s : Schema language} {t : Target s.relations} {name : String} {d : Declaration}
    (b : Admitted s t name d) (h : s.WF) : b.schema.WF where
  tables := h.tables
  roles := h.roles
  createdNames := h.createdNames
  views := h.views
  virtuals := h.virtuals
  names := h.names
  triggerNames := by
    intro tr ht
    rcases List.mem_cons.mp ht with rfl | old
    · exact b.allowed
    · exact h.triggerNames _ old
  triggers := List.nodup_cons.mpr ⟨b.fresh, h.triggers⟩

end Silmaril.Proofs.SQLite.Schema.TriggerBinding
