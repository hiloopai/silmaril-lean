module

public import Silmaril.Semantics.SQLite.Relational.Index.Defs

/-! # Theorems for the relational index specification

Theorem statements for the relational index model.

## Key results

1. **Full-index entry bound**: a full (non-partial) index has at most
   as many entries as the table has qualifying rows
   (`full_index_entries_le`).

2. **Partial predicate trichotomy**: every row is either included
   or excluded (`partial_trichotomy`).

3. **Column-only admissibility**: column-only indexes with no DESC and
   no partial predicate are admissible under any schema format
   (`column_only_admissible`).

## Open goals (Task namespace)

The following are stated conditionally, pending proof:

4. **NULL distinctness for UNIQUE**: `keysConflict` returns `false` when
   any key field is NULL.

5. **Comparison reflexivity**: `compareEntries` returns `.eq` for an entry
   compared with itself, given reflexive collations.
-/
@[expose] public section
namespace Silmaril.SQLite.Relational.Index

variable {Affinity Expr : Type}

/-! ## Full-index entry count -/

/-- A full (non-partial) index produces at most as many entries as
the source table has rows. -/
theorem full_index_entries_le
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (rows : List (Option Int64 × (Fin spec.tableWidth → SqlValue)))
    (_full : spec.predicate = none) :
    (expectedEntries spec eval rows).length ≤ rows.length := by
  unfold expectedEntries
  exact List.length_filterMap_le _ rows

/-! ## Partial predicate trichotomy -/

/-- Every row's predicate evaluation is either included, excluded, or
failed.  The three outcomes are mutually exclusive. -/
theorem partial_trichotomy
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (row : Fin spec.tableWidth → SqlValue) :
    rowIncluded spec eval row = some true ∨
    rowIncluded spec eval row = some false ∨
    rowIncluded spec eval row = none := by
  unfold rowIncluded
  generalize evalPredicate spec eval row = ep
  cases ep with
  | none => exact Or.inr (Or.inr rfl)
  | some truth =>
    cases truth with
    | sqlTrue => exact Or.inl rfl
    | sqlFalse => exact Or.inr (Or.inl rfl)
    | sqlNull => exact Or.inr (Or.inl rfl)

/-! ## Admissibility -/

/-- Column-only indexes with no DESC columns and no partial predicate
are admissible under any schema format. -/
theorem column_only_admissible
    (spec : IndexSpec Affinity Expr)
    (eval : ExprEval Expr)
    (hColumns : ∀ col ∈ spec.columns, ∃ pos, col.term = .column pos)
    (hNoDesc : ∀ col ∈ spec.columns, col.descending = false)
    (hNoPred : spec.predicate = none)
    (fmt : SchemaFormat) :
    spec.admissible fmt eval = true := by
  unfold IndexSpec.admissible IndexSpec.exprAdmissible IndexSpec.descAdmissible
    IndexSpec.exprDeterministic IndexSpec.predicateDeterministic
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact List.all_eq_true.mpr fun col hmem => by
      obtain ⟨pos, hpos⟩ := hColumns col hmem; simp [hpos]
  · exact List.all_eq_true.mpr fun col hmem => by
      have := hNoDesc col hmem; simp [this]
  · exact List.all_eq_true.mpr fun col hmem => by
      obtain ⟨pos, hpos⟩ := hColumns col hmem; simp [hpos]
  · simp [hNoPred]

/-! ## Restricted-fragment adapter -/

/-- An `IndexSpec` built from the restricted fragment is admissible under
any schema format with any evaluator, since it uses no expressions and
no DESC. -/
theorem ofColumnIndices_admissible
    (name table : String) (tableWidth : Nat)
    (columns : List (Fin tableWidth)) (hne : columns ≠ [])
    (unique : Bool) (fmt : SchemaFormat) (eval : ExprEval Empty) :
    (IndexSpec.ofColumnIndices name table tableWidth columns hne unique).admissible
      fmt eval = true := by
  unfold IndexSpec.ofColumnIndices IndexSpec.admissible IndexSpec.exprAdmissible
    IndexSpec.descAdmissible IndexSpec.exprDeterministic IndexSpec.predicateDeterministic
  simp [List.all_map, List.all_eq_true]

/-- Round-trip: projecting an `IndexSpec` built from `ofColumnIndices`
recovers the original restricted fragment. -/
def Task.toColumnIndices_roundTrip : Prop :=
  ∀ (name table : String) (tableWidth : Nat)
    (columns : List (Fin tableWidth)) (hne : columns ≠ []) (unique : Bool),
    (IndexSpec.ofColumnIndices name table tableWidth columns hne unique).toColumnIndices? =
      some (name, table, columns.map Fin.val, unique)

/-- Round-trip, stated conditionally. Checked on concrete examples in
`Examples.lean` (RF1, RF2 sections). -/
theorem toColumnIndices_ofColumnIndices_of
    (h : Task.toColumnIndices_roundTrip)
    {name table : String} {tableWidth : Nat}
    {columns : List (Fin tableWidth)} {hne : columns ≠ []} {unique : Bool} :
    (IndexSpec.ofColumnIndices name table tableWidth columns hne unique).toColumnIndices? =
      some (name, table, columns.map Fin.val, unique) :=
  h name table tableWidth columns hne unique

/-! ## Open goals -/

/-- NULL distinctness for UNIQUE: when any key field is NULL,
`keysConflict` returns `false`. -/
def Task.unique_null_distinct : Prop :=
  ∀ (Affinity Expr : Type) (spec : IndexSpec Affinity Expr)
    (env : CollationEnv) (key1 key2 : List SqlValue) (i : Nat),
    i < key1.length →
    (key1[i]? = some .null ∨ key2[i]? = some .null) →
    key1.length = key2.length →
    key1.length = spec.columns.length →
    keysConflict spec env key1 key2 = false

/-- When any key field is NULL, keysConflict returns false. -/
theorem unique_null_distinct_of
    (h : Task.unique_null_distinct)
    {spec : IndexSpec Affinity Expr}
    {env : CollationEnv}
    {key1 key2 : List SqlValue}
    {i : Nat}
    (hi : i < key1.length)
    (hNull : key1[i]? = some .null ∨ key2[i]? = some .null)
    (hlen1 : key1.length = key2.length)
    (hlen2 : key1.length = spec.columns.length) :
    keysConflict spec env key1 key2 = false :=
  h _ _ spec env key1 key2 i hi hNull hlen1 hlen2

/-- Comparison reflexivity: `compareEntries` yields `.eq` for an entry
compared with itself, given reflexive collations.  For composite PK
locators, also requires that the PK metadata length matches the locator
width and collations are reflexive. -/
def Task.compareEntries_refl : Prop :=
  ∀ (Affinity Expr : Type) (spec : IndexSpec Affinity Expr)
    (env : CollationEnv) (pkMeta : List PKColumnInfo) (entry : IndexEntry),
    (∀ v, env.binary v v = .eq) →
    (∀ name cmp, env.compare name = some cmp → ∀ v, cmp v v = .eq) →
    entry.key.length = spec.columns.length →
    (match entry.locator with
     | .compositePK vals => vals.length = pkMeta.length
     | _ => True) →
    compareEntries spec env pkMeta entry entry = .eq

/-- Entry comparison reflexivity, stated conditionally. -/
theorem compareEntries_refl_of
    (h : Task.compareEntries_refl)
    {spec : IndexSpec Affinity Expr}
    {env : CollationEnv}
    {pkMeta : List PKColumnInfo}
    {entry : IndexEntry}
    (hBinary : ∀ v, env.binary v v = .eq)
    (hCompare : ∀ name cmp, env.compare name = some cmp → ∀ v, cmp v v = .eq)
    (hKeyLen : entry.key.length = spec.columns.length)
    (hPKLen : match entry.locator with
              | .compositePK vals => vals.length = pkMeta.length
              | _ => True) :
    compareEntries spec env pkMeta entry entry = .eq :=
  h _ _ spec env pkMeta entry hBinary hCompare hKeyLen hPKLen

end Silmaril.SQLite.Relational.Index
