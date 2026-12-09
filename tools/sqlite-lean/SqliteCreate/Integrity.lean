module

import Lean.Data.Json
public import Silmaril.Formats.Sqlite.File.Operation.Thms
public import Silmaril.Formats.Sqlite.Integrity.Check.Defs
public import Silmaril.Formats.Sqlite.Integrity.Decoder.Defs

open Silmaril.Formats
open Silmaril.Formats.Sqlite.Integrity

namespace SqliteIntegrity

/-! Native SQLite integrity-check command helper.

This is deliberately a scoped subset. It uses the existing byte decoder and
`Integrity.check`; it never calls the system SQLite library at runtime. System
SQLite is only a differential oracle in tests.
-/

structure TableInfo where
  sql : String
  name : String
  columns : List String
  definition : TableDef
  deriving Repr

public structure Options where
  quick : Bool := false
  database : String
  deriving Repr

private def isSpace (c : Char) : Bool := c = ' ' || c = '\t' || c = '\n' || c = '\r'

private def isPunct (c : Char) : Bool := c = '(' || c = ')' || c = ',' || c = ';'

private def finishToken (acc : String) (out : List String) : String × List String :=
  if acc.isEmpty then ("", out) else ("", acc :: out)

private partial def tokenizeAux : List Char → String → List String → List String
  | [], acc, out => (finishToken acc out).2.reverse
  | c :: cs, acc, out =>
    if isSpace c then
      let (_, out) := finishToken acc out
      tokenizeAux cs "" out
    else if isPunct c then
      let (_, out) := finishToken acc out
      tokenizeAux cs "" (c.toString :: out)
    else
      tokenizeAux cs (acc.push c) out

private def tokenize (sql : String) : List String := tokenizeAux sql.toList "" []

private def key (s : String) : String := s.toUpper

private def eqKey (a b : String) : Bool := key a == key b

private def isIdentToken (s : String) : Bool :=
  !(s = "(" || s = ")" || s = "," || s = ";")

private def stripTrailingSemicolon : List String → List String
  | [] => []
  | [";"] => []
  | t :: ts => t :: stripTrailingSemicolon ts

private def betweenParens? : List String → Option (List String × List String)
  | "(" :: rest =>
    let rec go : List String → List String → Option (List String × List String)
      | [], _ => none
      | ")" :: tail, acc => some (acc.reverse, tail)
      | t :: tail, acc => go tail (t :: acc)
    go rest []
  | _ => none

private def splitCommasAux : List String → List String → List (List String) → Option (List (List String))
  | [], acc, out =>
    if acc.isEmpty then none else some (out.reverse ++ [acc.reverse])
  | "," :: rest, acc, out =>
    if acc.isEmpty then none else splitCommasAux rest [] (acc.reverse :: out)
  | t :: rest, acc, out => splitCommasAux rest (t :: acc) out

private def splitCommas (tokens : List String) : Option (List (List String)) :=
  splitCommasAux tokens [] []

private def parseColumn? (tokens : List String) : Option (String × Bool × Bool × Bool) := do
  let name ← tokens.head?
  if !isIdentToken name then none else
  let rest := tokens.tail!
  if rest.isEmpty then some (name, false, false, false) else
  if rest.length == 1 && eqKey rest[0]! "INTEGER" then
    some (name, true, false, false)
  else if rest.length == 2 && eqKey rest[0]! "NOT" && eqKey rest[1]! "NULL" then
    some (name, false, true, false)
  else if rest.length == 3 && eqKey rest[0]! "INTEGER" && eqKey rest[1]! "PRIMARY" &&
      eqKey rest[2]! "KEY" then
    some (name, false, false, true)
  else if rest.length == 3 && eqKey rest[0]! "INTEGER" && eqKey rest[1]! "NOT" &&
      eqKey rest[2]! "NULL" then
    some (name, true, true, false)
  else if rest.length == 5 && eqKey rest[0]! "INTEGER" && eqKey rest[1]! "PRIMARY" &&
      eqKey rest[2]! "KEY" && eqKey rest[3]! "NOT" && eqKey rest[4]! "NULL" then
    some (name, false, false, true)
  else none

private def findColumn? (columns : List String) (name : String) : Option Nat :=
  (columns.zipIdx.find? fun entry => eqKey entry.1 name).map Prod.snd

private def parseTable? (sql : String) : Option TableInfo := do
  let toks := stripTrailingSemicolon (tokenize sql)
  match toks with
  | create :: tableKw :: name :: rest =>
    if !(eqKey create "CREATE" && eqKey tableKw "TABLE" && isIdentToken name) then none else
    let (inside, tail) ← betweenParens? rest
    if !(stripTrailingSemicolon tail).isEmpty then none else
    let columnTokens ← splitCommas inside
    let parsed ← columnTokens.mapM parseColumn?
    let columns := parsed.map (·.1)
    let rowidAliases := (parsed.zipIdx.filterMap fun entry => if entry.1.2.2.2 then some entry.2 else none)
    let rowidAlias ← match rowidAliases with | [] => some none | [i] => some (some i) | _ => none
    let integerAffinity := parsed.zipIdx.filterMap fun entry =>
      if entry.1.2.1 then some entry.2 else none
    let notNull := parsed.zipIdx.filterMap fun entry =>
      if entry.1.2.2.1 then some entry.2 else none
    some ⟨sql, name, columns, ⟨name, columns.length, rowidAlias, integerAffinity, notNull, []⟩⟩
  | _ => none

private def parseIndex? (tables : List TableInfo) (sql : String) : Option IndexDef := do
  let toks := stripTrailingSemicolon (tokenize sql)
  let (unique, rest) ← match toks with
    | create :: second :: third :: rest =>
      if !eqKey create "CREATE" then none
      else if eqKey second "UNIQUE" && eqKey third "INDEX" then some (true, rest)
      else if eqKey second "INDEX" then some (false, third :: rest)
      else none
    | create :: second :: rest =>
      if eqKey create "CREATE" && eqKey second "INDEX" then some (false, rest) else none
    | _ => none
  match rest with
  | name :: onKw :: tableName :: tail =>
    if !(eqKey onKw "ON" && isIdentToken name && isIdentToken tableName) then none else
    let table ← tables.find? fun table => eqKey table.name tableName
    let (inside, after) ← betweenParens? tail
    if !(stripTrailingSemicolon after).isEmpty then none else
    let columnGroups ← splitCommas inside
    let columns ← columnGroups.mapM fun
      | [column] => findColumn? table.columns column
      | _ => none
    if columns.isEmpty then none else
    some ⟨name, tableName, columns, unique⟩
  | _ => none

private def schemaRows (db : Database) : List SchemaRow :=
  db.schemaCells.filterMap fun cell => SchemaRow.ofRecord? cell.record

private def buildDefinitions (db : Database) : List (String × Definition) :=
  let rows := schemaRows db
  let tables := rows.filterMap fun row => parseTable? row.sql
  rows.filterMap fun row =>
    match parseTable? row.sql with
    | some table => some (row.sql, .table table.definition)
    | none =>
      match parseIndex? tables row.sql with
      | some index => some (row.sql, .index index)
      | none => none

private def interpretation (db : Database) : Interpretation :=
  let definitions := buildDefinitions db
  fun sql => (definitions.find? fun entry => entry.1 = sql).map Prod.snd

/-- CLI-independent native integrity outcome. This is the reusable seam for
other SQLite executables: it contains no JSON, process exit code or path I/O. -/
public inductive Status where
  | clean
  | invalid
  | unsupported
  deriving DecidableEq, Repr

/-- Where a result was decided. Structural decode/admission/checking is kept
separate from logical schema interpretation and logical profile checks. -/
public inductive Stage where
  | decode
  | structuralAdmission
  | structuralCheck
  | logicalInterpretation
  | logicalCheck
  deriving DecidableEq, Repr

/-- A pure integrity result. `gap?` is set exactly for unsupported inputs after
byte decoding; `failure?` is set exactly for diagnosed invalid inputs. -/
public structure CheckResult where
  profile : Profile
  status : Status
  stage : Stage
  gap? : Option Gap := none
  failure? : Option Failure := none
  deriving DecidableEq, Repr

/-- Unsupported diagnostics exposed through the shared operation boundary.
`gap? = none` is reserved for byte decoding failure before a `Database` exists. -/
public structure UnsupportedDiagnostic where
  stage : Stage
  gap? : Option Gap := none
  deriving DecidableEq, Repr

/-- Diagnosed corruption exposed through the shared operation boundary. The
ordinary case carries the checker failure. The internal fallback preserves the
channel distinction if a malformed `CheckResult` is constructed elsewhere. -/
public inductive CorruptionDiagnostic where
  | failure (stage : Stage) (failure : Failure)
  | malformedResult (stage : Stage)
  deriving DecidableEq, Repr

/-- Interpret the CLI-independent integrity seam as the shared operation
`Outcome`, keeping unsupported inputs distinct from diagnosed corruption.

This is an envelope adapter only. It does not assert agreement with
`Integrated.Operation.report` or with any VACUUM observation; #10257's checker
continues to own its concrete DDL bootstrap, stage tags and leaf-index
quick/full coverage. -/
public def CheckResult.toOutcome (result : CheckResult) :
    _root_.Silmaril.Formats.Sqlite.File.Operation.Outcome Unit UnsupportedDiagnostic CorruptionDiagnostic :=
  match result with
  | { status := .clean, .. } => .ok ()
  | { status := .unsupported, stage, gap?, .. } => .unsupported ⟨stage, gap?⟩
  | { status := .invalid, stage, failure?, .. } =>
    match failure? with
    | some failure => .invalid (.failure stage failure)
    | none => .invalid (.malformedResult stage)

private def cleanResult (profile : Profile) : CheckResult :=
  { profile, status := .clean, stage := .logicalCheck }

private def unsupportedResult (profile : Profile) (stage : Stage) (gap : Option Gap) : CheckResult :=
  { profile, status := .unsupported, stage, gap? := gap }

private def invalidResult (profile : Profile) (stage : Stage) (failure : Failure) : CheckResult :=
  { profile, status := .invalid, stage, failure? := some failure }

/-- Run the native checker on an already decoded database with an explicit
logical interpretation. This is the executable checker without filesystem or
JSON concerns. -/
public def checkDatabase (profile : Profile) (policy : Policy) (interp : Interpretation)
    (db : Database) : CheckResult :=
  match physicalGap? db with
  | some gap => unsupportedResult profile .structuralAdmission (some gap)
  | none =>
    match physicalFailure? policy db with
    | some failure => invalidResult profile .structuralCheck failure
    | none =>
      match logicalGap? interp db with
      | some gap => unsupportedResult profile .logicalInterpretation (some gap)
      | none =>
        match profile.failure? interp db with
        | some failure => invalidResult profile .logicalCheck failure
        | none => cleanResult profile

/-- Shared-operation view of `checkDatabase`. -/
public def checkDatabaseOutcome (profile : Profile) (policy : Policy) (interp : Interpretation)
    (db : Database) : _root_.Silmaril.Formats.Sqlite.File.Operation.Outcome Unit UnsupportedDiagnostic CorruptionDiagnostic :=
  (checkDatabase profile policy interp db).toOutcome

/-- Decode bytes, then run `checkDatabase` with an interpretation chosen from
the decoded database. A decode failure is structural and unsupported. -/
public def checkBytesWith (profile : Profile) (policy : Policy)
    (interpOf : Database → Interpretation) (bytes : Bytes) : CheckResult :=
  match decode? bytes with
  | none => unsupportedResult profile .decode none
  | some db => checkDatabase profile policy (interpOf db) db

/-- Shared-operation byte-snapshot view of `checkBytesWith`. This is the
concrete tool-side consumption of `File.Operation.ByteSnapshot`; it does not
make the library depend on the executable. -/
public def checkSnapshotWith (profile : Profile) (policy : Policy)
    (interpOf : Database → Interpretation) (snapshot : _root_.Silmaril.Formats.Sqlite.File.Operation.ByteSnapshot) :
    _root_.Silmaril.Formats.Sqlite.File.Operation.Outcome Unit UnsupportedDiagnostic CorruptionDiagnostic :=
  (checkBytesWith profile policy interpOf snapshot.bytes).toOutcome

/-- The concrete CLI instance's default pure checker. It uses the small DDL
interpretation in this module; callers needing another schema semantics should
use `checkBytesWith` or `checkDatabase`. -/
public def checkBytes (profile : Profile) (bytes : Bytes) : CheckResult :=
  checkBytesWith profile {} interpretation bytes

/-- Shared-operation byte-snapshot view of the concrete CLI checker. -/
public def checkSnapshot (profile : Profile) (snapshot : _root_.Silmaril.Formats.Sqlite.File.Operation.ByteSnapshot) :
    _root_.Silmaril.Formats.Sqlite.File.Operation.Outcome Unit UnsupportedDiagnostic CorruptionDiagnostic :=
  checkSnapshotWith profile {} interpretation snapshot

private def gapCode : Gap → String
  | .headerPageCount => "header-page-count"
  | .lockBytePage => "lock-byte-page"
  | .journalMode => "journal-mode"
  | .freelist => "freelist"
  | .autoVacuum => "auto-vacuum"
  | .encoding => "encoding"
  | .schemaFormat => "schema-format"
  | .interiorPage => "interior-page"
  | .freeblock => "freeblock"
  | .overflow => "overflow"
  | .text => "text"
  | .schema => "schema"
  | .coherence => "coherence"
  | .record => "record"
  | .affinity => "affinity"
  | .keyDomain => "key-domain"

private def gapMessage : Gap → String
  | .headerPageCount => "header page-count is zero or not authoritative"
  | .lockBytePage => "database reaches SQLite's lock-byte page, outside this ownership model"
  | .journalMode => "only rollback-journal database headers are admitted; WAL is refused"
  | .freelist => "freelist pages are not checked by this native slice yet"
  | .autoVacuum => "auto-vacuum pointer-map pages are not checked by this native slice yet"
  | .encoding => "only UTF-8 databases are admitted"
  | .schemaFormat => "schema format is outside 1..4"
  | .interiorPage => "interior b-tree pages are outside this leaf-only native slice"
  | .freeblock => "b-tree freeblock chains are not checked by this native slice yet"
  | .overflow => "overflow payload chains are not checked by this native slice yet"
  | .text => "a record contains TEXT bytes that the native decoder did not decode as UTF-8"
  | .schema => "sqlite_schema contains SQL outside the supported DDL subset"
  | .coherence => "interpreted schema metadata is not coherent"
  | .record => "a table row has a record shape outside the supported table definition"
  | .affinity => "a table row has INTEGER-affinity TEXT requiring an unsupported numeric-conversion check"
  | .keyDomain => "an index key uses values outside the supported NULL/integer key domain"

private def failureCode : Failure → String
  | .geometry => "geometry"
  | .trailing => "trailing"
  | .pageList => "page-list"
  | .page n => s!"page-{n}"
  | .catalog => "catalog"
  | .notNull => "not-null"
  | .indexCount name => s!"index-count:{name}"
  | .index name => s!"index-membership:{name}"
  | .unique name => s!"unique:{name}"

private def failureMessage : Failure → String
  | .geometry => "database header geometry or file length is invalid"
  | .trailing => "bytes after the header page-count are disallowed by the active policy"
  | .pageList => "decoded page list length disagrees with the header page count"
  | .page n => s!"b-tree leaf page {n} violates layout, ordering, reserved-tail or unallocated-byte checks"
  | .catalog => "sqlite_schema catalog rows, names, roots or ownership are inconsistent"
  | .notNull => "a supported table row violates a NOT NULL column"
  | .indexCount name => s!"index {name} has a different entry count than its table"
  | .index name => s!"full check found a table row missing from index {name}"
  | .unique name => s!"full check found a duplicate key for UNIQUE index {name}"

private def profileName : Profile → String
  | .quick => "quick"
  | .full => "full"

private def stageCode : Stage → String
  | .decode => "decode"
  | .structuralAdmission => "structural-admission"
  | .structuralCheck => "structural-check"
  | .logicalInterpretation => "logical-interpretation"
  | .logicalCheck => "logical-check"

private def profileScope (profile : Profile) : Lean.Json :=
  Lean.Json.mkObj [
    ("native", Lean.toJson true),
    ("runtimeFallback", Lean.toJson false),
    ("sqliteVersionOracle", Lean.toJson "tests only; no runtime call"),
    ("supportedClass", Lean.toJson "rollback-journal UTF-8 databases with authoritative page count, no freelist/auto-vacuum/interior/freeblock/overflow pages, supported sqlite_schema DDL, rowid tables, NULL/integer index keys"),
    ("checks", Lean.toJson ([
      "header geometry and page-count admission",
      "leaf b-tree cell layout/order/coverage hooks",
      "global page ownership over schema/table/index roots",
      "catalog name/type/table/root agreement",
      "NOT NULL constraints",
      "index-vs-table entry counts (quick and full)"] ++
      (match profile with
      | .quick => []
      | .full => ["per-row index membership", "UNIQUE indexes"]))),
    ("unsupported", Lean.toJson [
      "WAL or hot-journal recovery semantics",
      "freelist and auto-vacuum pointer-map checking",
      "interior b-tree pages and overflow chains in this command path",
      "partial table-only integrity checks",
      "FOREIGN KEY checks",
      "CHECK constraints, virtual tables, WITHOUT ROWID, STRICT typing and general SQLite DDL"])]

private def output (profile : Profile) (status : String) (fields : List (String × Lean.Json)) : Lean.Json :=
  Lean.Json.mkObj ([("tool", Lean.toJson "sqlite_lean"),
    ("command", Lean.toJson "integrity-check"),
    ("profile", Lean.toJson (profileName profile)),
    ("status", Lean.toJson status),
    ("scope", profileScope profile)] ++ fields)

private def CheckResult.toJsonAndExit (result : CheckResult) : Lean.Json × UInt32 :=
  let stage := ("stage", Lean.toJson (stageCode result.stage))
  match result.status with
  | .clean =>
    (output result.profile "clean" [("result", Lean.toJson "ok"), stage], 0)
  | .invalid =>
    match result.failure? with
    | some failure =>
      (output result.profile "invalid" [
        ("result", Lean.toJson "corrupt"), stage,
        ("failure", Lean.toJson (failureCode failure)),
        ("diagnostic", Lean.toJson (failureMessage failure))], 1)
    | none =>
      (output result.profile "invalid" [
        ("result", Lean.toJson "corrupt"), stage,
        ("failure", Lean.toJson "internal"),
        ("diagnostic", Lean.toJson "invalid result carried no failure")], 1)
  | .unsupported =>
    let (gap, diagnostic) := match result.gap? with
      | some gap => (gapCode gap, gapMessage gap)
      | none => ("decode", "file bytes do not decode to the bounded SQLite page model")
    (output result.profile "unsupported" [
      ("result", Lean.toJson "inconclusive"), stage,
      ("gap", Lean.toJson gap),
      ("diagnostic", Lean.toJson diagnostic)], 3)

private def rejectSidecars (path : System.FilePath) : IO Unit := do
  for suffix in ["-journal", "-wal", "-shm"] do
    if ← (System.FilePath.mk (path.toString ++ suffix)).pathExists then
      throw (IO.userError s!"SQLite sidecar present ({path}{suffix}); expected a clean immutable snapshot")

private def readSnapshot (path : System.FilePath) : IO _root_.Silmaril.Formats.Sqlite.File.Operation.ByteSnapshot := do
  let canonical ← IO.FS.realPath path
  rejectSidecars path
  rejectSidecars canonical
  let before ← canonical.metadata
  unless before.type == .file do
    throw (IO.userError "expected a regular SQLite database file")
  let raw ← IO.FS.readBinFile canonical
  rejectSidecars path
  rejectSidecars canonical
  let after ← canonical.metadata
  unless after.type == .file && after.byteSize == before.byteSize && raw.size == before.byteSize.toNat do
    throw (IO.userError "database snapshot changed while it was being read")
  pure ⟨⟨raw⟩⟩

/-- Run `sqlite_lean integrity-check`. Exit codes from this helper are:
0 clean, 1 diagnosed invalid, 3 unsupported/inconclusive. Usage and I/O
exceptions are reported by the top-level CLI wrapper. -/
public def run (options : Options) : IO UInt32 := do
  let profile := if options.quick then Profile.quick else Profile.full
  let snapshot ← readSnapshot (System.FilePath.mk options.database)
  let (json, code) := (checkBytes profile snapshot.bytes).toJsonAndExit
  IO.println json.compress
  pure code

end SqliteIntegrity
