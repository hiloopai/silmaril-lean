module
public import Silmaril.Formats.Sqlite.Integrity.Index.Inventory.Defs

/-! # Decoded index-taxonomy fixtures

Synthetic constants mirroring the PRAGMA metadata of
`data/index-taxonomy.db` (stock SQLite 3.46.1). Each fixture is a
`Descriptor` that records the full `index_list` / `index_xinfo` output
for one index. The `.db` file, its generation script and native PRAGMA
dump are documented in `data/README.md`.

These fixtures are read-only references: they let downstream checks
(and future proofs) pattern-match on concrete index metadata without
running SQLite. The existing `Integrity/Fixtures/Defs.lean` provides the
restricted `IndexDef`-level fixtures for the current proof scope; these
extend that with the full taxonomy.

**Convention:** fixture names match the index names in the database.
Where the name would start with `sqlite_autoindex_`, the prefix is
dropped and replaced with `auto_`. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Index.Fixtures
open Silmaril.Formats.Sqlite.Integrity.Index

def col (cid : Nat) (name : String) (desc : Bool := false)
    (coll : Collation := .binary) : IndexXInfoEntry :=
  ⟨0, .column cid, name, desc, coll, true⟩

def expr (desc : Bool := false) (coll : Collation := .binary) : IndexXInfoEntry :=
  ⟨0, .expression, "", desc, coll, true⟩

def rowidTail : IndexXInfoEntry :=
  ⟨0, .column 0 /- placeholder -/, "", false, .binary, false⟩

def pkTail (cid : Nat) (name : String) : IndexXInfoEntry :=
  ⟨0, .column cid, name, false, .binary, false⟩

/-! ### Explicit indexes on rowid tables -/

/-- `CREATE INDEX idx_plain_a ON t_plain(a)` -/
def idx_plain_a : Descriptor where
  name    := "idx_plain_a"
  table   := "t_plain"
  origin  := .explicit
  unique  := false
  isPartial := false
  storage := .secondaryRowid
  columns := [col 0 "a", rowidTail]

/-- `CREATE UNIQUE INDEX idx_plain_bc ON t_plain(b, c)` -/
def idx_plain_bc : Descriptor where
  name    := "idx_plain_bc"
  table   := "t_plain"
  origin  := .explicit
  unique  := true
  isPartial := false
  storage := .secondaryRowid
  columns := [col 1 "b", col 2 "c", rowidTail]

/-- `CREATE INDEX idx_plain_b_desc ON t_plain(b DESC)` -/
def idx_plain_b_desc : Descriptor where
  name    := "idx_plain_b_desc"
  table   := "t_plain"
  origin  := .explicit
  unique  := false
  isPartial := false
  storage := .secondaryRowid
  columns := [col 1 "b" (desc := true), rowidTail]

/-- `CREATE INDEX idx_composite_mixed ON t_composite_pk(a ASC, b DESC)` -/
def idx_composite_mixed : Descriptor where
  name    := "idx_composite_mixed"
  table   := "t_composite_pk"
  origin  := .explicit
  unique  := false
  isPartial := false
  storage := .secondaryRowid
  columns := [col 0 "a", col 1 "b" (desc := true), rowidTail]

/-- `CREATE INDEX idx_nocase ON t_plain(a COLLATE NOCASE)` -/
def idx_nocase : Descriptor where
  name    := "idx_nocase"
  table   := "t_plain"
  origin  := .explicit
  unique  := false
  isPartial := false
  storage := .secondaryRowid
  columns := [col 0 "a" (coll := .nocase), rowidTail]

/-- `CREATE INDEX idx_binary ON t_plain(a COLLATE BINARY)` -/
def idx_binary : Descriptor where
  name    := "idx_binary"
  table   := "t_plain"
  origin  := .explicit
  unique  := false
  isPartial := false
  storage := .secondaryRowid
  columns := [col 0 "a", rowidTail]

/-- `CREATE INDEX idx_partial ON t_plain(a) WHERE b > 1` -/
def idx_partial : Descriptor where
  name    := "idx_partial"
  table   := "t_plain"
  origin  := .explicit
  unique  := false
  isPartial := true
  storage := .secondaryRowid
  columns := [col 0 "a", rowidTail]

/-- `CREATE INDEX idx_partial_nn ON t_plain(a) WHERE c IS NOT NULL` -/
def idx_partial_nn : Descriptor where
  name    := "idx_partial_nn"
  table   := "t_plain"
  origin  := .explicit
  unique  := false
  isPartial := true
  storage := .secondaryRowid
  columns := [col 0 "a", rowidTail]

/-- `CREATE INDEX idx_expr ON t_plain(length(a))` -/
def idx_expr : Descriptor where
  name    := "idx_expr"
  table   := "t_plain"
  origin  := .explicit
  unique  := false
  isPartial := false
  storage := .secondaryRowid
  columns := [expr, rowidTail]

/-- `CREATE INDEX idx_expr_multi ON t_plain(b + 1, upper(a))` -/
def idx_expr_multi : Descriptor where
  name    := "idx_expr_multi"
  table   := "t_plain"
  origin  := .explicit
  unique  := false
  isPartial := false
  storage := .secondaryRowid
  columns := [expr, expr, rowidTail]

/-- `CREATE INDEX idx_expr_partial ON t_plain(lower(a)) WHERE b > 0` -/
def idx_expr_partial : Descriptor where
  name    := "idx_expr_partial"
  table   := "t_plain"
  origin  := .explicit
  unique  := false
  isPartial := true
  storage := .secondaryRowid
  columns := [expr, rowidTail]

/-- `CREATE UNIQUE INDEX idx_unique_partial ON t_plain(a) WHERE b IS NOT NULL` -/
def idx_unique_partial : Descriptor where
  name    := "idx_unique_partial"
  table   := "t_plain"
  origin  := .explicit
  unique  := true
  isPartial := true
  storage := .secondaryRowid
  columns := [col 0 "a", rowidTail]

/-- `CREATE UNIQUE INDEX idx_null_uniq ON t_null_unique(a)` -/
def idx_null_uniq : Descriptor where
  name    := "idx_null_uniq"
  table   := "t_null_unique"
  origin  := .explicit
  unique  := true
  isPartial := false
  storage := .secondaryRowid
  columns := [col 0 "a", rowidTail]

/-- `CREATE UNIQUE INDEX idx_null_comp ON t_null_composite(a, b)` -/
def idx_null_comp : Descriptor where
  name    := "idx_null_comp"
  table   := "t_null_composite"
  origin  := .explicit
  unique  := true
  isPartial := false
  storage := .secondaryRowid
  columns := [col 0 "a", col 1 "b", rowidTail]

/-! ### Autoindexes from PRIMARY KEY -/

/-- `sqlite_autoindex_t_text_pk_1` from `TEXT PRIMARY KEY` -/
def auto_t_text_pk_1 : Descriptor where
  name    := "sqlite_autoindex_t_text_pk_1"
  table   := "t_text_pk"
  origin  := .primaryKey
  unique  := true
  isPartial := false
  storage := .secondaryRowid
  columns := [col 0 "code", rowidTail]

/-- `sqlite_autoindex_t_composite_pk_1` from `PRIMARY KEY (a, b)` -/
def auto_t_composite_pk_1 : Descriptor where
  name    := "sqlite_autoindex_t_composite_pk_1"
  table   := "t_composite_pk"
  origin  := .primaryKey
  unique  := true
  isPartial := false
  storage := .secondaryRowid
  columns := [col 0 "a", col 1 "b", rowidTail]

/-! ### Autoindexes from UNIQUE constraints -/

/-- `sqlite_autoindex_t_unique_col_1` from `email TEXT UNIQUE` -/
def auto_t_unique_col_1 : Descriptor where
  name    := "sqlite_autoindex_t_unique_col_1"
  table   := "t_unique_col"
  origin  := .uniqueConstraint
  unique  := true
  isPartial := false
  storage := .secondaryRowid
  columns := [col 1 "email", rowidTail]

/-- `sqlite_autoindex_t_multi_unique_1` from `code TEXT UNIQUE` -/
def auto_t_multi_unique_1 : Descriptor where
  name    := "sqlite_autoindex_t_multi_unique_1"
  table   := "t_multi_unique"
  origin  := .uniqueConstraint
  unique  := true
  isPartial := false
  storage := .secondaryRowid
  columns := [col 1 "code", rowidTail]

/-- `sqlite_autoindex_t_multi_unique_2` from `serial INTEGER UNIQUE` -/
def auto_t_multi_unique_2 : Descriptor where
  name    := "sqlite_autoindex_t_multi_unique_2"
  table   := "t_multi_unique"
  origin  := .uniqueConstraint
  unique  := true
  isPartial := false
  storage := .secondaryRowid
  columns := [col 2 "serial", rowidTail]

/-! ### WITHOUT ROWID indexes -/

/-- `sqlite_autoindex_t_wro_1` — clustered table-key B-tree for
    `t_wro(x, y) WITHOUT ROWID`. -/
def auto_t_wro_1 : Descriptor where
  name    := "sqlite_autoindex_t_wro_1"
  table   := "t_wro"
  origin  := .primaryKey
  unique  := true
  isPartial := false
  storage := .clusteredTableKey
  columns := [col 0 "x", col 1 "y",
              ⟨2, .column 0, "", false, .binary, false⟩ /- tail: not key -/]

/-- `CREATE INDEX idx_wro_z ON t_wro(z)` — secondary index on WITHOUT
    ROWID table; tail has PK columns (x, y) instead of rowid. -/
def idx_wro_z : Descriptor where
  name    := "idx_wro_z"
  table   := "t_wro"
  origin  := .explicit
  unique  := false
  isPartial := false
  storage := .secondaryWithoutRowid
  columns := [col 2 "z", pkTail 0 "x", pkTail 1 "y"]

/-- `CREATE UNIQUE INDEX idx_wro_z_unique ON t_wro(z)` -/
def idx_wro_z_unique : Descriptor where
  name    := "idx_wro_z_unique"
  table   := "t_wro"
  origin  := .explicit
  unique  := true
  isPartial := false
  storage := .secondaryWithoutRowid
  columns := [col 2 "z", pkTail 0 "x", pkTail 1 "y"]

/-- `sqlite_autoindex_t_wro_single_1` — clustered key for single-column
    WITHOUT ROWID. -/
def auto_t_wro_single_1 : Descriptor where
  name    := "sqlite_autoindex_t_wro_single_1"
  table   := "t_wro_single"
  origin  := .primaryKey
  unique  := true
  isPartial := false
  storage := .clusteredTableKey
  columns := [col 0 "k"]

/-! ### Virtual-table family examples -/

/-- FTS5: `ft_docs`. Shadow tables visible in sqlite_master. -/
def vt_ft_docs : VirtualFamily := .fts5

/-- FTS5 with external content: `ft_docs_ext`. Same family. -/
def vt_ft_docs_ext : VirtualFamily := .fts5

/-- FTS3: `ft_legacy`. -/
def vt_ft_legacy : VirtualFamily := .fts3

/-- FTS4: `ft_four`. -/
def vt_ft_four : VirtualFamily := .fts4

/-- R*Tree: `rt_boxes`. -/
def vt_rt_boxes : VirtualFamily := .rtree

/-! ### Classification helpers for the fixture set -/

/-- All explicit-index fixtures. -/
def explicitIndexes : List Descriptor :=
  [idx_plain_a, idx_plain_bc, idx_plain_b_desc, idx_composite_mixed,
   idx_nocase, idx_binary, idx_partial, idx_partial_nn,
   idx_expr, idx_expr_multi, idx_expr_partial, idx_unique_partial,
   idx_null_uniq, idx_null_comp,
   idx_wro_z, idx_wro_z_unique]

/-- All autoindex fixtures. -/
def autoIndexes : List Descriptor :=
  [auto_t_text_pk_1, auto_t_composite_pk_1,
   auto_t_unique_col_1, auto_t_multi_unique_1, auto_t_multi_unique_2,
   auto_t_wro_1, auto_t_wro_single_1]

/-- Indexes within the restricted proof scope (project to `IndexDef`). -/
def restrictedIndexes : List Descriptor :=
  (explicitIndexes ++ autoIndexes).filter (·.inRestrictedScope)

/-- Virtual-table families exercised by the fixture. -/
def virtualFamilies : List VirtualFamily :=
  [.fts5, .fts3, .fts4, .rtree]

end Silmaril.Formats.Sqlite.Integrity.Index.Fixtures
