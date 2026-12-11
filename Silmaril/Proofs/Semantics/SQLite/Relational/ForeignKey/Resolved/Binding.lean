module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.Resolved.Defs

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.Binding

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.Resolved (Language Table Schema nameKey Ordered)
open Silmaril.SQLite.Relational.ForeignKey.Binding

variable {L : Language} {E : Type}

theorem column_iff (t : Table L) (wf : t.WF) (name : String) (i : Fin t.width) :
    column? t name = some i ↔ nameKey (t.column i).name = nameKey name := by
  have sound (j) (found : column? t name = some j) :
      nameKey (t.column j).name = nameKey name :=
    beq_iff_eq.mp (List.find?_some (p := fun k => nameKey (t.column k).name == nameKey name) found)
  refine ⟨sound i, fun named => ?_⟩
  cases h : column? t name with
  | none => exact False.elim ((List.find?_eq_none.mp h) i (by simp) (beq_iff_eq.mpr named))
  | some j => exact congrArg some (wf.names ((sound j h).trans named.symm))

private theorem columns_iff (t : Table L) (wf : t.WF) (names : List String)
    (ids : List (Fin t.width)) :
    names.mapM (column? t) = some ids ↔ Named t ids names := by
  unfold Named
  induction names generalizing ids with
  | nil => cases ids <;> simp
  | cons n ns ih =>
    cases ids <;> simp [List.mapM_cons, Option.bind_eq_some_iff, column_iff t wf, ih]

/-- Explicit index scan after name resolution. Distinct *index* positions
are required: SQLite's inner loop does not mark requested names as used. -/
theorem eligible_iff_scan (t : Table L) (wf : t.WF) (key : Resolved.ColumnKey t.width)
    (wanted : List (Fin t.width)) (names : List String)
    (named : Named t wanted names) (distinct : key.positions.columns.Nodup) :
    eligible t key wanted = true ↔
      key.positions.columns.length = names.length ∧
      (∀ i ∈ key.positions.columns, nameKey (t.column i).name ∈ names.map nameKey) ∧
      (∀ k ∈ key.columns, nameKey k.collation = nameKey (t.collation k.value)) := by
  have arity : wanted.length = names.length := by
    simpa using congrArg List.length named
  have member (i : Fin t.width) :
      nameKey (t.column i).name ∈ names.map nameKey ↔ i ∈ wanted := by
    rw [← named, List.mem_map]
    constructor
    · rintro ⟨j, hj, eq⟩
      exact wf.names eq ▸ hj
    · exact fun h => ⟨i, h, rfl⟩
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    member, ← arity]
  constructor
  · rintro ⟨perm, coll⟩
    exact ⟨perm.length_eq, perm.subset, coll⟩
  · rintro ⟨len, incl, coll⟩
    exact ⟨(List.subperm_of_subset distinct incl).perm_of_length_le len.ge, coll⟩

theorem parent_iff (t : Table L) (wf : t.WF) (names : Option (Key String))
    (terms : List (Ordered (Fin t.width))) :
    parentTerms? t names = some terms ↔ ParentTarget t names terms := by
  cases names <;>
    simp [parentTerms?, ParentTarget, eligible, guard, columns_iff t wf, Option.bind_eq_some_iff]

theorem bind_iff (source : TableSchema Affinity E) (child parent : Table L)
    (cw : child.WF) (pw : parent.WF) (key : Key source.Index) (names : Option (Key String))
    (pairs : List (Pair child parent)) :
    bind? source child parent key names = some pairs ↔
      ∃ ids terms, Named child ids (key.columns.map source.name) ∧
        ParentTarget parent names terms ∧ ids.length = terms.length ∧
        (terms.map (·.value)).Nodup ∧ ids.zip terms = pairs := by
  simp [bind?, -List.mapM_map, Option.bind_eq_some_iff, columns_iff child cw, parent_iff parent pw, guard, and_assoc]

theorem candidate_origin (t : Table L) (key : Resolved.ColumnKey t.width) :
    key ∈ candidates t ↔ t.primaryKey? = some key ∨
      ∃ idx ∈ t.indexes, idx.uniqueColumnKey? = some key ∧
        (t.indexDecl idx).unique = true ∧ (t.indexDecl idx).predicate = none := by
  simp only [candidates, List.mem_append, Option.mem_toList, List.mem_filterMap]
  constructor
  · rintro (pk | ⟨idx, mem, ok⟩)
    · exact .inl pk
    · exact .inr ⟨idx, mem, ok, Table.candidate_unconditional idx ok⟩
  · rintro (pk | ⟨idx, mem, ok, _⟩)
    · exact .inl pk
    · exact .inr ⟨idx, mem, ok⟩

theorem table_wf (s : Schema L) (wf : s.WF) (name : String) (t : Table L)
    (found : table? s name = some t) : t.WF := by
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  exact wf.tables entry mem

theorem catalog_binding (s : Schema L) (wf : s.WF) (catalog : Catalog Affinity E)
    (name : String) (slot : Nat) (b : Bound L)
    (found : fromCatalog? s catalog name slot = some b) :
    ∃ source : TableSchema Affinity E, ∃ fk : ForeignKey source.Index,
      catalog.tables name = some source ∧ source.foreignKeys[slot]? = some fk ∧
      table? s name = some b.child ∧ table? s fk.parentTable = some b.parent ∧
      Named b.child (b.pairs.map Prod.fst) (fk.child.columns.map source.name) ∧
      ParentTarget b.parent (some fk.parentColumns) (b.pairs.map Prod.snd) := by
  simp only [fromCatalog?, lookup?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
  obtain ⟨source, hs, fk, hf, c, hc, p, hp, pairs, ok, rfl⟩ := found
  obtain ⟨ids, terms, named, target, len, _, rfl⟩ :=
    (bind_iff source c p (table_wf s wf _ _ hc) (table_wf s wf _ _ hp) _ _ _).mp ok
  refine ⟨source, fk, hs, hf, hc, hp, ?_, ?_⟩
  · simpa only [List.map_fst_zip len.le] using named
  · simpa only [List.map_snd_zip len.ge] using target

private theorem store_names (t : TableSchema Affinity E) (names : List String)
    (ids : List t.Index) (found : names.mapM t.findColumn = some ids) :
    ids.map t.name = names := by
  induction names generalizing ids with
  | nil => simp at found; simp [← found]
  | cons n ns ih =>
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at found
    obtain ⟨i, hi, is, his, rfl⟩ := found
    simp [t.findColumn_eq_some_iff n i |>.mp hi, ih _ his]

/-- Agreement on the common domain of the two selectors. The D2 catalog
and resolved schema describe the same database and use the same table key. -/
theorem common_parent {I : Type} (s : Schema L) (catalog : Catalog Affinity E)
    (fk : ForeignKey I) (store : TableSchema Affinity E) (t : Table L)
    (pairs : List (I × store.Index)) (terms : List (Ordered (Fin t.width)))
    (legacy : catalog.tables fk.parentTable = some store ∧ fk.resolveParent store = some pairs)
    (selected : table? s fk.parentTable = some t ∧ ParentTarget t (some fk.parentColumns) terms) :
    nameKey t.name = nameKey fk.parentTable ∧
      Named t (terms.map (·.value)) ((pairs.map Prod.snd).map store.name) := by
  have identity := List.find?_some
    (p := fun x : Table L => nameKey x.name == nameKey fk.parentTable) selected.1
  refine ⟨beq_iff_eq.mp identity, ?_⟩
  obtain ⟨ids, named, _, rfl⟩ := selected.2
  have old := legacy.2
  simp [ForeignKey.resolveParent, Option.bind_eq_some_iff] at old
  obtain ⟨cols, found, ⟨_, len⟩, rfl⟩ := old
  rw [List.map_snd_zip len.ge, store_names store _ _ found]
  simpa [List.map_map, Function.comp_def] using named

end Silmaril.Proofs.SQLite.Relational.ForeignKey.Binding
