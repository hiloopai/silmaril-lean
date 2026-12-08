module

/-!
# SQLite Limit Profile

Compile-time and connection-level limits from SQLite's `sqlite3_limit()`
interface and hard-coded constants. Each limit is traced to the official
documentation and source for a stated version.

## Reference

* SQLite 3.46.1 limits: <https://www.sqlite.org/limits.html>
* `sqlite3_limit()` API: <https://www.sqlite.org/c3ref/limit.html>
* Source: `src/main.c` `sqlite3_limit`, `src/sqliteLimit.h` defaults,
  `src/sqliteInt.h` `BMS` (join table cap).

## Design

A `LimitProfile` carries the twelve `sqlite3_limit()` values plus
hard-coded structural constants (join table cap). Values use `Nat`
(nonneg); SQLite's C `int` representation is not modeled.

### What a profile does and does not decide

A limit profile constrains **fragment metrics measurable from an AST** and
**connection/runtime configuration**. It does *not* decide:

* `SQLITE_LIMIT_SQL_LENGTH` — byte length of the source text, not
  derivable from a parsed AST.
* `SQLITE_LIMIT_VDBE_OP` — opcode count, a compiler output.
* `SQLITE_LIMIT_LENGTH` — maximum string/BLOB/row byte length, a
  runtime data property.
* `SQLITE_LIMIT_LIKE_PATTERN_LENGTH` — LIKE/GLOB pattern byte length,
  a runtime string property.
* `SQLITE_LIMIT_TRIGGER_DEPTH` — trigger recursion depth, a runtime
  execution property.
* `SQLITE_LIMIT_WORKER_THREADS` — thread pool size, connection config.

These are recorded in `LimitProfile` for completeness (they are
`sqlite3_limit()` values) but are not consumed by any AST metric
predicate. See `Metrics/Defs.lean` for the AST-decidable fragment.

### Zero and unbounded conventions

For `SQLITE_LIMIT_WORKER_THREADS`, zero means "no worker threads"
(the default). For all other limits, zero is a valid restrictive value
(e.g. `SQLITE_LIMIT_FUNCTION_ARG = 0` forbids all function calls with
arguments). `sqlite3_limit(db, id, -1)` queries without changing; we
model only nonneg values.
-/

@[expose] public section

namespace Silmaril.SQLite.Limits

/-- The twelve `sqlite3_limit()` category identifiers.
    Enum values match `SQLITE_LIMIT_*` constants in `sqlite3.h`. -/
inductive LimitId where
  | length          -- 0: SQLITE_LIMIT_LENGTH
  | sqlLength       -- 1: SQLITE_LIMIT_SQL_LENGTH
  | column          -- 2: SQLITE_LIMIT_COLUMN
  | exprDepth       -- 3: SQLITE_LIMIT_EXPR_DEPTH
  | compoundSelect  -- 4: SQLITE_LIMIT_COMPOUND_SELECT
  | vdbeOp          -- 5: SQLITE_LIMIT_VDBE_OP
  | functionArg     -- 6: SQLITE_LIMIT_FUNCTION_ARG
  | attached        -- 7: SQLITE_LIMIT_ATTACHED
  | likePatternLength -- 8: SQLITE_LIMIT_LIKE_PATTERN_LENGTH
  | variableNumber  -- 9: SQLITE_LIMIT_VARIABLE_NUMBER
  | triggerDepth    -- 10: SQLITE_LIMIT_TRIGGER_DEPTH
  | workerThreads   -- 11: SQLITE_LIMIT_WORKER_THREADS
  deriving DecidableEq, Repr

/-- Hard-coded structural limits not adjustable via `sqlite3_limit()`.

    * `joinTableCap`: the `BMS` constant in `src/sqliteInt.h`
      (`sizeof(Bitmask)*8` where `Bitmask` is `u64`), giving 64 as the
      maximum number of source tables in a single join. This is enforced
      during query planning (`src/where.c`) and cannot be changed at
      runtime or compile time without redefining `Bitmask`.
      Ref: SQLite 3.46.1 `src/sqliteInt.h` line ~380. -/
structure HardLimits where
  /-- Maximum source tables in a single join (BMS = 64). -/
  joinTableCap : Nat := 64
  deriving DecidableEq, Repr

/-- The connection-level limit profile. Each field is the
    `sqlite3_limit()` value for the corresponding category.

    Default values are from `src/sqliteLimit.h` in SQLite 3.46.1 with
    standard compile-time settings. The compile-time maxima
    (`SQLITE_MAX_*`) are the hard upper bounds for `sqlite3_limit()`;
    setting a value above the compile-time maximum silently clips to it.

    Fields are `Nat` (nonnegative). SQLite's C API uses `int`; negative
    values in `sqlite3_limit()` query without changing. -/
structure LimitProfile where
  /-- `SQLITE_LIMIT_LENGTH`: max string, BLOB or row byte length.
      Default 1,000,000,000. Runtime/data limit, not AST-decidable. -/
  length : Nat := 1000000000
  /-- `SQLITE_LIMIT_SQL_LENGTH`: max SQL statement byte length.
      Default 1,000,000,000. Source-text limit, not AST-decidable. -/
  sqlLength : Nat := 1000000000
  /-- `SQLITE_LIMIT_COLUMN`: max columns in a table, result set,
      index, or `ORDER BY`/`GROUP BY`. Default 2000.
      **AST-measurable** per context. -/
  column : Nat := 2000
  /-- `SQLITE_LIMIT_EXPR_DEPTH`: max expression tree depth.
      Default 1000. **AST-measurable** with caveats: SQLite counts
      depth after parenthesis removal and expression rewrites during
      name resolution; the raw AST depth is an approximation. -/
  exprDepth : Nat := 1000
  /-- `SQLITE_LIMIT_COMPOUND_SELECT`: max terms in a compound SELECT
      (UNION / INTERSECT / EXCEPT / UNION ALL). Default 500.
      **AST-measurable.** -/
  compoundSelect : Nat := 500
  /-- `SQLITE_LIMIT_VDBE_OP`: max VDBE instructions in a prepared
      statement. Default 250,000,000. Compiler output, not AST-decidable. -/
  vdbeOp : Nat := 250000000
  /-- `SQLITE_LIMIT_FUNCTION_ARG`: max arguments to a function.
      Default 127 (`SQLITE_MAX_FUNCTION_ARG` in `src/sqliteLimit.h`).
      **AST-measurable.** -/
  functionArg : Nat := 127
  /-- `SQLITE_LIMIT_ATTACHED`: max attached databases. Default 10.
      Connection config, not AST-decidable. -/
  attached : Nat := 10
  /-- `SQLITE_LIMIT_LIKE_PATTERN_LENGTH`: max LIKE/GLOB pattern
      byte length. Default 50000. Runtime string, not AST-decidable. -/
  likePatternLength : Nat := 50000
  /-- `SQLITE_LIMIT_VARIABLE_NUMBER`: max host-parameter index
      (`?NNN`). Default 32766 (note: 32766, not 32767).
      **AST-measurable** as the maximum resolved parameter index. -/
  variableNumber : Nat := 32766
  /-- `SQLITE_LIMIT_TRIGGER_DEPTH`: max trigger recursion.
      Default 1000. Runtime execution, not AST-decidable. -/
  triggerDepth : Nat := 1000
  /-- `SQLITE_LIMIT_WORKER_THREADS`: max worker threads.
      Default 0 (no workers). Connection config. Zero means none,
      unlike other limits where zero is restrictive. -/
  workerThreads : Nat := 0
  /-- Hard-coded structural limits (not adjustable). -/
  hard : HardLimits := {}
  deriving DecidableEq, Repr

/-- The standard default profile for SQLite 3.46.1 with default
    compile-time settings. -/
def LimitProfile.default : LimitProfile := {}

/-- Look up a `sqlite3_limit()` category value. -/
def LimitProfile.get (p : LimitProfile) : LimitId → Nat
  | .length => p.length
  | .sqlLength => p.sqlLength
  | .column => p.column
  | .exprDepth => p.exprDepth
  | .compoundSelect => p.compoundSelect
  | .vdbeOp => p.vdbeOp
  | .functionArg => p.functionArg
  | .attached => p.attached
  | .likePatternLength => p.likePatternLength
  | .variableNumber => p.variableNumber
  | .triggerDepth => p.triggerDepth
  | .workerThreads => p.workerThreads

/-- Set a `sqlite3_limit()` category value. -/
def LimitProfile.set (p : LimitProfile) (id : LimitId) (val : Nat) : LimitProfile :=
  match id with
  | .length => { p with length := val }
  | .sqlLength => { p with sqlLength := val }
  | .column => { p with column := val }
  | .exprDepth => { p with exprDepth := val }
  | .compoundSelect => { p with compoundSelect := val }
  | .vdbeOp => { p with vdbeOp := val }
  | .functionArg => { p with functionArg := val }
  | .attached => { p with attached := val }
  | .likePatternLength => { p with likePatternLength := val }
  | .variableNumber => { p with variableNumber := val }
  | .triggerDepth => { p with triggerDepth := val }
  | .workerThreads => { p with workerThreads := val }

/-- Raw numeric ordering: `wider.Relaxes stricter` holds when every field
    in `wider` is `≥` the corresponding field in `stricter`.

    **This is NOT the restrictiveness order** for zero-disabled fields
    (`exprDepth`, `compoundSelect`, `vdbeOp`, `triggerDepth`), where
    compile-time 0 means "checking code not compiled" = no limit
    (most permissive), yet `0 ≤ 1000` in `ℕ`. Use `SemanticProfile.Relaxes`
    for the restrictiveness-correct lattice order on those fields.

    The parameter names `wider`/`stricter` are accurate only when all
    zero-disabled fields are positive; they are retained as a boundary
    utility for contract checking. -/
structure LimitProfile.Relaxes (wider stricter : LimitProfile) : Prop where
  length : stricter.length ≤ wider.length
  sqlLength : stricter.sqlLength ≤ wider.sqlLength
  column : stricter.column ≤ wider.column
  exprDepth : stricter.exprDepth ≤ wider.exprDepth
  compoundSelect : stricter.compoundSelect ≤ wider.compoundSelect
  vdbeOp : stricter.vdbeOp ≤ wider.vdbeOp
  functionArg : stricter.functionArg ≤ wider.functionArg
  attached : stricter.attached ≤ wider.attached
  likePatternLength : stricter.likePatternLength ≤ wider.likePatternLength
  variableNumber : stricter.variableNumber ≤ wider.variableNumber
  triggerDepth : stricter.triggerDepth ≤ wider.triggerDepth
  workerThreads : stricter.workerThreads ≤ wider.workerThreads
  joinTableCap : stricter.hard.joinTableCap ≤ wider.hard.joinTableCap

/-- Look up the limit bound for any `LimitId` from a `Relaxes` proof. -/
theorem LimitProfile.Relaxes.forId {wider stricter : LimitProfile}
    (rel : wider.Relaxes stricter) (id : LimitId) :
    stricter.get id ≤ wider.get id :=
  match id with
  | .length => rel.length | .sqlLength => rel.sqlLength | .column => rel.column
  | .exprDepth => rel.exprDepth | .compoundSelect => rel.compoundSelect
  | .vdbeOp => rel.vdbeOp | .functionArg => rel.functionArg
  | .attached => rel.attached | .likePatternLength => rel.likePatternLength
  | .variableNumber => rel.variableNumber | .triggerDepth => rel.triggerDepth
  | .workerThreads => rel.workerThreads

/-- `Relaxes` is reflexive. -/
theorem LimitProfile.Relaxes.refl (p : LimitProfile) : p.Relaxes p :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
   Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
   Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

/-- `Relaxes` is transitive. -/
theorem LimitProfile.Relaxes.trans {a b c : LimitProfile}
    (hab : a.Relaxes b) (hbc : b.Relaxes c) : a.Relaxes c :=
  ⟨Nat.le_trans hbc.length hab.length,
   Nat.le_trans hbc.sqlLength hab.sqlLength,
   Nat.le_trans hbc.column hab.column,
   Nat.le_trans hbc.exprDepth hab.exprDepth,
   Nat.le_trans hbc.compoundSelect hab.compoundSelect,
   Nat.le_trans hbc.vdbeOp hab.vdbeOp,
   Nat.le_trans hbc.functionArg hab.functionArg,
   Nat.le_trans hbc.attached hab.attached,
   Nat.le_trans hbc.likePatternLength hab.likePatternLength,
   Nat.le_trans hbc.variableNumber hab.variableNumber,
   Nat.le_trans hbc.triggerDepth hab.triggerDepth,
   Nat.le_trans hbc.workerThreads hab.workerThreads,
   Nat.le_trans hbc.joinTableCap hab.joinTableCap⟩

/-- `get` after `set` on the same id returns the new value. -/
theorem LimitProfile.get_set_same (p : LimitProfile) (id : LimitId) (val : Nat) :
    (p.set id val).get id = val := by
  cases id <;> simp [LimitProfile.set, LimitProfile.get]

/-- `get` after `set` on a different id is unchanged. -/
theorem LimitProfile.get_set_other (p : LimitProfile) {id₁ id₂ : LimitId} (val : Nat)
    (hne : id₁ ≠ id₂) : (p.set id₁ val).get id₂ = p.get id₂ := by
  cases id₁ <;> cases id₂ <;> simp_all [LimitProfile.set, LimitProfile.get]

/-- `set` preserves the hard limits. -/
theorem LimitProfile.hard_set (p : LimitProfile) (id : LimitId) (val : Nat) :
    (p.set id val).hard = p.hard := by
  cases id <;> simp [LimitProfile.set]

end Silmaril.SQLite.Limits
