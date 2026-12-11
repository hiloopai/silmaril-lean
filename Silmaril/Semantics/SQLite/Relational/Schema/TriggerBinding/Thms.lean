module

public import Silmaril.Semantics.SQLite.Relational.Schema.TriggerBinding.Defs
public import Silmaril.Semantics.SQLite.Relational.Schema.Generated.Thms
import Silmaril.Proofs.Semantics.SQLite.Relational.Schema.TriggerBinding.Binding

/-! Column overlap, exact event-specific references and schema extension. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Resolved.TriggerBinding

open SelectWhere (Expr)
open Substitution (ColumnRef)

variable {L : Language} {r : Relations L} (t : Target r)

theorem lookup?_none (c : String) :
    lookup? t c = none ↔ ∀ j, nameKey (columnName t j) ≠ nameKey c := by
  simp [lookup?]

theorem lookup?_iff (hu : Function.Injective fun j => nameKey (columnName t j))
    (c : String) (j : Fin t.width) :
    lookup? t c = some j ↔ nameKey (columnName t j) = nameKey c :=
  Proofs.SQLite.Schema.TriggerBinding.lookup?_iff t hu c j

theorem updateOf_names (cols : List String) : (updateOf t cols).map Prod.fst = cols := by
  simp [updateOf, Function.comp_def]

theorem overlap_iff (hu : Function.Injective fun j => nameKey (columnName t j))
    (cols : List String) (assigned : List (Fin t.width)) :
    Overlap t cols assigned ↔
      cols = [] ∨ ∃ c ∈ cols, ∃ j ∈ assigned, nameKey (columnName t j) = nameKey c := by
  simp only [Overlap, lookup?_iff t hu]

/-- With an unknown head, the remaining names must match. Even when the
tail is empty this does not become an unrestricted UPDATE trigger. -/
theorem overlap_unknown (c : String) (h : lookup? t c = none)
    (cs : List String) (assigned : List (Fin t.width)) :
    Overlap t (c :: cs) assigned ↔ ∃ x ∈ cs, ∃ j ∈ assigned, lookup? t x = some j := by
  simp [Overlap, h]

theorem unknown_only {cols : List String} (h : cols ≠ [])
    (miss : ∀ c ∈ cols, lookup? t c = none) (assigned : List (Fin t.width)) :
    ¬Overlap t cols assigned := by
  rintro (empty | ⟨c, hc, _, _, hit⟩)
  · exact h empty
  · simp [miss c hc] at hit

theorem image?_iff {event : TriggerEvent} (q : Option String) (im : Image event) :
    image? event q = some im ↔ q.map nameKey = some (nameKey (qualifier im)) :=
  Proofs.SQLite.Schema.TriggerBinding.image?_iff q im

theorem bind?_iff (hu : Function.Injective fun j => nameKey (columnName t j))
    {event : TriggerEvent} (c : ColumnRef) (ref : TriggerRef t event) :
    bind? t event c = some ref ↔
      c.tableName.map nameKey = some (nameKey (qualifier ref.1)) ∧
      nameKey (columnName t ref.2) = nameKey c.columnName := by
  rcases ref with ⟨im, j⟩
  simp [bind?, Option.bind_eq_some_iff, image?_iff, lookup?_iff t hu]

variable {s : Schema language} {t : Target s.relations} {name : String} {d : Declaration}

theorem resolve?_eq_some_iff (tr : Trigger s.relations) :
    resolve? s t name d = some tr ↔ ∃ b : Admitted s t name d, b.trigger = tr := by
  by_cases h : Admitted s t name d <;> simp [resolve?, h]

theorem resolve?_eq_none_iff :
    resolve? s t name d = none ↔ ¬Admitted s t name d := by
  simp [resolve?]

theorem refuse_read {e : Expr ColumnRef} (he : e ∈ expressions d)
    {c : ColumnRef} (hc : c ∈ Generated.reads e) (h : bind? t d.event c = none) :
    resolve? s t name d = none := by
  refine resolve?_eq_none_iff.mpr fun b => ?_
  simpa [h] using b.bound e he c hc

namespace Admitted

variable (b : Admitted s t name d)

include b in
theorem uniqueNames : Function.Injective fun j => nameKey (columnName t j) :=
  List.nodup_ofFn.mp b.distinct

theorem exactRead {e : Expr ColumnRef} (he : e ∈ expressions d)
    {c : ColumnRef} (hc : c ∈ Generated.reads e) :
    bind? t d.event c = some (b.rename c) := by
  obtain ⟨x, h⟩ := Option.isSome_iff_exists.mp (b.bound e he c hc)
  simp [rename, h]

theorem reference_iff {e : Expr ColumnRef} (he : e ∈ expressions d)
    {c : ColumnRef} (hc : c ∈ Generated.reads e) (ref : TriggerRef t d.event) :
    b.rename c = ref ↔
      c.tableName.map nameKey = some (nameKey (qualifier ref.1)) ∧
      nameKey (columnName t ref.2) = nameKey c.columnName := by
  rw [← bind?_iff t b.uniqueNames, b.exactRead he hc, Option.some.injEq]

/-- Replacing the total substitution by *any* other extension of the
partial binding on these reads gives exactly the same expression tree. -/
theorem independent {e : Expr ColumnRef} (he : e ∈ expressions d)
    (f : ColumnRef → TriggerRef t d.event)
    (h : ∀ c ∈ Generated.reads e, bind? t d.event c = some (f c)) :
    e.mapRef b.rename = e.mapRef f :=
  (Generated.mapRef_eq_iff e _ _).2 fun c hc =>
    Option.some.inj ((b.exactRead he hc).symm.trans (h c hc))

theorem header : b.trigger.name = name ∧ b.trigger.target = t ∧
    b.trigger.target.timing = d.timing ∧ b.trigger.event = d.event :=
  ⟨rfl, rfl, b.timing.symm, rfl⟩

theorem program : b.trigger.guard = d.guard.map (Expr.mapRef b.rename) ∧
    b.trigger.first :: b.trigger.rest = d.body.map (Expr.mapRef b.rename) := by
  refine ⟨rfl, ?_⟩
  exact congrArg (List.map (Expr.mapRef b.rename)) (List.cons_head_tail b.body)

/-- The resolved entry uses the target's spelling. SQLite's tbl_name
may instead retain the spelling from the ON clause. -/
theorem entry : (⟨.trigger, name, t.name⟩ : Entry) ∈ b.schema.entries ∧
    nameKey t.name = nameKey d.target := by
  refine ⟨?_, b.target.symm⟩
  exact List.mem_append_right _ List.mem_cons_self

theorem schemaWF (h : s.WF) : b.schema.WF :=
  Proofs.SQLite.Schema.TriggerBinding.schemaWF b h

end Admitted
end Silmaril.SQLite.Relational.Resolved.TriggerBinding
