module

public import Silmaril.Semantics.SQLite.Relational.Schema.Resolved.Defs

/-! Consequences for dependencies, identity and catalog interpretation. -/

@[expose] public section

namespace Silmaril.SQLite.Relational.Resolved

variable {L : Language} {n : Nat} {t : Table L}

theorem Source.Ranked.decreases {rank : Fin n → Nat} {i : Fin n} {src : Source L n}
    (h : src.Ranked rank i) : ∀ j ∈ src.dependencies, rank j < rank i := by
  cases h with
  | supplied => simp [Source.dependencies]
  | generated _ _ lower => exact lower

/-- Acyclic even for forward references and chains mixing VIRTUAL and STORED. -/
theorem Table.WF.wellFounded (h : t.WF) : WellFounded t.depends := by
  obtain ⟨rank, hr⟩ := h.ranked
  exact Subrelation.wf (fun {j i} dep => (hr i).decreases j dep) (measure rank).wf

theorem Table.WF.aliasInteger (h : t.WF) {i a} (ha : t.layout = .alias i a) :
    t.supplied i ∧ (t.column i).type.canAliasRowId = true := by
  have valid := ha ▸ h.layout
  cases valid
  constructor <;> assumption

theorem Table.WF.withoutRowidSupplied (h : t.WF) {pk} (hp : t.layout = .withoutRowid pk) :
    ∀ i ∈ pk.positions.columns, t.supplied i := by
  have valid := hp ▸ h.layout
  cases valid
  assumption

/-- The clustered primary tree contributes one table entry and no PK index entry. -/
theorem Table.withoutRowidEntries {pk} (hp : t.layout = .withoutRowid pk) :
    t.entries.length = 1 + t.uniqueKeys.length + t.created.length := by
  simp [Table.entries, Table.indexes, hp, Nat.add_comm, Nat.add_assoc]

/-- The candidate filter is conservative about uniqueness and partial indexes
even after projection to the relational catalog. -/
theorem Table.candidate_unconditional (idx : Index L t.width) {key}
    (h : idx.uniqueColumnKey? = some key) :
    (t.indexDecl idx).unique = true ∧ (t.indexDecl idx).predicate = none := by
  rcases idx with ⟨_, u, _, p⟩ | idx | idx
  · cases u <;> cases p <;> first | exact ⟨rfl, rfl⟩ | contradiction
  all_goals exact ⟨rfl, rfl⟩

theorem Index.partial_not_candidate (idx : CreatedIndex L n) (e : L.expr (Fin n)) :
    (Index.created { idx with predicate := some e }).uniqueColumnKey? = none := by
  cases idx with
  | mk _ u _ _ => cases u <;> rfl

end Silmaril.SQLite.Relational.Resolved
