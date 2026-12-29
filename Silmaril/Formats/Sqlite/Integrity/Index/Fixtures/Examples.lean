module
import Silmaril.Formats.Sqlite.Integrity.Index.Fixtures.Defs

/-! # Metadata assertions for the index-taxonomy fixtures

Each `example` checks a structural property of a fixture `Descriptor`
against the PRAGMA metadata documented in `data/README.md`. These are
compile-time assertions via `decide`: they fail the build if a fixture
constant disagrees with the documented metadata.

The assertions cover:
- Origin classification (`explicit` / `primaryKey` / `uniqueConstraint`)
- Uniqueness flag
- Partial-index flag
- Storage kind
- Key-column count and expression presence
- Restricted-scope projection (which fixtures project to `IndexDef`)
- Virtual-table family shadow-table counts
-/
namespace Silmaril.Formats.Sqlite.Integrity.Index.Fixtures

open Silmaril.Formats.Sqlite.Integrity.Index

/-! ## Origin classification -/

example : idx_plain_a.origin = .explicit := by decide
example : idx_plain_bc.origin = .explicit := by decide
example : idx_partial.origin = .explicit := by decide
example : idx_expr.origin = .explicit := by decide
example : auto_t_text_pk_1.origin = .primaryKey := by decide
example : auto_t_composite_pk_1.origin = .primaryKey := by decide
example : auto_t_wro_1.origin = .primaryKey := by decide
example : auto_t_wro_single_1.origin = .primaryKey := by decide
example : auto_t_unique_col_1.origin = .uniqueConstraint := by decide
example : auto_t_multi_unique_1.origin = .uniqueConstraint := by decide
example : auto_t_multi_unique_2.origin = .uniqueConstraint := by decide

/-! ## Uniqueness -/

example : idx_plain_a.unique = false := by decide
example : idx_plain_bc.unique = true := by decide
example : idx_unique_partial.unique = true := by decide
example : idx_null_uniq.unique = true := by decide
example : idx_null_comp.unique = true := by decide
example : idx_wro_z.unique = false := by decide
example : idx_wro_z_unique.unique = true := by decide
example : auto_t_text_pk_1.unique = true := by decide
example : auto_t_composite_pk_1.unique = true := by decide
example : auto_t_unique_col_1.unique = true := by decide

/-! ## Partial-index flag -/

example : idx_plain_a.isPartial = false := by decide
example : idx_partial.isPartial = true := by decide
example : idx_partial_nn.isPartial = true := by decide
example : idx_expr_partial.isPartial = true := by decide
example : idx_unique_partial.isPartial = true := by decide
example : idx_expr.isPartial = false := by decide
example : idx_nocase.isPartial = false := by decide
-- Autoindexes are never partial
example : auto_t_text_pk_1.isPartial = false := by decide
example : auto_t_wro_1.isPartial = false := by decide

/-! ## Storage kind -/

example : idx_plain_a.storage = .secondaryRowid := by decide
example : idx_plain_bc.storage = .secondaryRowid := by decide
example : idx_partial.storage = .secondaryRowid := by decide
example : idx_expr.storage = .secondaryRowid := by decide
example : auto_t_text_pk_1.storage = .secondaryRowid := by decide
example : auto_t_composite_pk_1.storage = .secondaryRowid := by decide
example : auto_t_unique_col_1.storage = .secondaryRowid := by decide
-- WITHOUT ROWID secondary indexes
example : idx_wro_z.storage = .secondaryWithoutRowid := by decide
example : idx_wro_z_unique.storage = .secondaryWithoutRowid := by decide
-- WITHOUT ROWID clustered table-key
example : auto_t_wro_1.storage = .clusteredTableKey := by decide
example : auto_t_wro_single_1.storage = .clusteredTableKey := by decide

/-! ## Key-column counts -/

example : idx_plain_a.keyColumns.length = 1 := by decide
example : idx_plain_bc.keyColumns.length = 2 := by decide
example : idx_composite_mixed.keyColumns.length = 2 := by decide
example : idx_expr_multi.keyColumns.length = 2 := by decide
example : idx_null_comp.keyColumns.length = 2 := by decide
example : auto_t_composite_pk_1.keyColumns.length = 2 := by decide
example : auto_t_wro_1.keyColumns.length = 2 := by decide

/-! ## Expression detection -/

example : idx_plain_a.hasExpression = false := by decide
example : idx_plain_bc.hasExpression = false := by decide
example : idx_expr.hasExpression = true := by decide
example : idx_expr_multi.hasExpression = true := by decide
example : idx_expr_partial.hasExpression = true := by decide
example : idx_nocase.hasExpression = false := by decide
-- Autoindexes never have expressions
example : auto_t_text_pk_1.hasExpression = false := by decide

/-! ## DESC detection -/

example : idx_plain_a.hasDescending = false := by decide
example : idx_plain_b_desc.hasDescending = true := by decide
example : idx_composite_mixed.hasDescending = true := by decide
example : idx_nocase.hasDescending = false := by decide

/-! ## Non-binary collation detection -/

example : idx_plain_a.hasNonBinaryCollation = false := by decide
example : idx_nocase.hasNonBinaryCollation = true := by decide
example : idx_binary.hasNonBinaryCollation = false := by decide

/-! ## Restricted-scope projection -/

-- These project to the existing IndexDef
example : idx_plain_a.inRestrictedScope = true := by decide
example : idx_plain_bc.inRestrictedScope = true := by decide
example : idx_null_uniq.inRestrictedScope = true := by decide
example : idx_null_comp.inRestrictedScope = true := by decide

-- These do NOT project (outside restricted scope)
example : idx_partial.inRestrictedScope = false := by decide         -- partial
example : idx_expr.inRestrictedScope = false := by decide             -- expression
example : idx_plain_b_desc.inRestrictedScope = false := by decide     -- DESC
example : idx_nocase.inRestrictedScope = false := by decide            -- non-BINARY collation
example : idx_unique_partial.inRestrictedScope = false := by decide    -- partial + unique
example : idx_wro_z.inRestrictedScope = false := by decide             -- WITHOUT ROWID
example : auto_t_text_pk_1.inRestrictedScope = false := by decide     -- autoindex

-- Verify toRestricted? succeeds for in-scope descriptors
example : (idx_plain_a.toRestricted?).isSome = true := by decide
example : (idx_plain_bc.toRestricted?).isSome = true := by decide

-- Out-of-scope returns none
example : (idx_partial.toRestricted?).isNone = true := by decide
example : (idx_expr.toRestricted?).isNone = true := by decide

/-! ## Virtual-table shadow-table counts -/

example : VirtualFamily.fts5.shadowSuffixes.length = 5 := by decide
example : VirtualFamily.fts3.shadowSuffixes.length = 3 := by decide
example : VirtualFamily.fts4.shadowSuffixes.length = 5 := by decide
example : VirtualFamily.rtree.shadowSuffixes.length = 3 := by decide
example : VirtualFamily.geopoly.shadowSuffixes.length = 3 := by decide

/-! ## Collection completeness -/

example : explicitIndexes.length = 16 := by decide
example : autoIndexes.length = 7 := by decide
example : virtualFamilies.length = 4 := by decide
-- restrictedIndexes: explicit, non-partial, non-expression, ASC, BINARY, secondaryRowid
-- idx_plain_a, idx_plain_bc, idx_binary, idx_null_uniq, idx_null_comp
example : restrictedIndexes.length = 5 := by decide

/-! ## splitRecord: key/locator partitioning -/

-- idx_plain_a has 1 key + 1 tail = 2 columns; split a 2-element record
example : idx_plain_a.splitRecord (α := String) ["x", "rowid"] =
    some ⟨["x"], ["rowid"]⟩ := by decide

-- idx_plain_bc has 2 keys + 1 tail = 3 columns
example : idx_plain_bc.splitRecord (α := String) ["b", "c", "rid"] =
    some ⟨["b", "c"], ["rid"]⟩ := by decide

-- idx_wro_z on WITHOUT ROWID: 1 key + 2 PK tail columns = 3 columns
example : idx_wro_z.splitRecord (α := String) ["z", "x", "y"] =
    some ⟨["z"], ["x", "y"]⟩ := by decide

-- Too-short record returns none
example : idx_plain_a.splitRecord (α := String) ["x"] = none := by decide

-- keyArity / locatorArity
example : idx_plain_a.keyArity = 1 := by decide
example : idx_plain_a.locatorArity = 1 := by decide
example : idx_plain_bc.keyArity = 2 := by decide
example : idx_plain_bc.locatorArity = 1 := by decide
example : idx_wro_z.keyArity = 1 := by decide
example : idx_wro_z.locatorArity = 2 := by decide
example : auto_t_wro_1.keyArity = 2 := by decide
-- Clustered table-key: auto_t_wro_1 has 2 key + 1 tail (the remaining column)
example : auto_t_wro_1.locatorArity = 1 := by decide

end Silmaril.Formats.Sqlite.Integrity.Index.Fixtures
