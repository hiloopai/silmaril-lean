import Lean
import Silmaril.Elf.Sqlelf.SectionsSql.ExampleExec.Thms
import Silmaril.Elf.Sqlelf.SectionsSql.Claims.Thms
import Silmaril.Elf.CAbi.Bridge.Fixtures
import Silmaril.Crypto.SHA256

/-!
# `sqlelf-pages`: SQLELF `elf_sections` tables for the explorer's ELF tab

```
lake env .lake/build/bin/sqlelf-pages OUTDIR             write OUTDIR/elf/sqlelf/{index.json, f/SLUG.json, blob/SLUG.bin}
lake env .lake/build/bin/sqlelf-pages --verify OUTDIR    re-derive everything and compare with OUTDIR/elf/sqlelf
lake env .lake/build/bin/sqlelf-pages --self-test OUTDIR write, verify, check the outcome fixtures and reject edits
```

Run from the repository root. For each artifact the tool

1. reads the file at its path, and checks its size and SHA-256 against the Lean module, the
   SHA-256 against the artifact's receipt file, and the bytes against the bytes in the
   environment (`include_bytes`). The blob `F` that the theorems name must be the blob of those
   bytes;
2. computes the table by running the Lean projection natively:
   `Silmaril.Elf.Sqlelf.SectionsSql.Claims.summary path F` for the outcome and `cellsAt? path F k` for
   each rowid. Every cell shown comes from this run, not from a list kept by the tool;
3. **imports the checked theorem module** (`….Thms`, built with `lake build --wfail`) and reads
   each theorem's statement. A statement must be `summary path F = S`, `cellsAt? path F k = some cs`,
   or the negation of one of these (`≠` or `¬ … = …`). `path` and `F` must be this artifact's
   constants, `k` a literal rowid, and `S` and `cs` literals. Any other statement, including
   one with hypotheses, stops the tool. The tool decodes the literal and compares it with the
   native run. A proved claim that differs from the run, or a refuted claim that equals it,
   stops the tool, because then the run and the kernel disagree. A theorem marks a row only
   through its statement. The tool never reads a theorem's name for this;
4. collects each theorem's axioms (`Lean.collectAxioms`) and declaration line, and reads the
   standard axioms from `policy.toml`. An exception listed there does not make a theorem
   standard: the explorer shows a warning for any axiom outside `standard`.

The explorer's view (`explore/views/elf.js`, statuses from `explore/sqlelf_status.js`) shows a row
as proved only when a theorem states that row's rowid and exact cells and its axioms are
standard. The conditional theorems of `Claims.Thms` and `SectionsSql.Thms` are exported as the
meaning of the claims and mark no row.
-/

open Lean
open Silmaril.SQLite.Relational
open Silmaril.Elf.Sqlelf.SectionsSql hiding Expr
open Silmaril.Elf.Sqlelf.SectionsSql.Claims (Summary summary cellsAt?)

namespace SqlelfPages

/-! ## Artifacts -/

structure Artifact where
  slug : String
  title : String
  /-- The namespace of `path`, `F` and the theorem module `ns ++ Thms`. -/
  ns : Name
  path : String
  sha256 : String
  size : Nat
  /-- The bytes in the environment (`include_bytes`). -/
  bytes : ByteArray
  F : Silmaril.X86.Link.Blob
  /-- A `sha256sum` receipt file that must list the file's digest and name. -/
  receipt : String
  /-- `(label, text)` pairs; `url:` labels are links. -/
  provenance : List (String × String)

def artifacts : List Artifact := [
  { slug := "example-exec", ns := `Silmaril.Elf.Sqlelf.SectionsSql.ExampleExec
    title := "example-exec.elf: static x86-64 ET_EXEC (gcc 13.3 -O1, -nostdlib, stripped)"
    path := ExampleExec.path, sha256 := ExampleExec.sha256, size := ExampleExec.size
    bytes := Silmaril.Project.Formats.exampleExec.data, F := ExampleExec.F
    receipt := "examples/project-formats/RECEIPTS.sha256"
    provenance := [
      ("source", "examples/project-formats/example-exec.c (written for this repository)"),
      ("build", "examples/project-formats/build.sh: gcc 13.3.0 (Ubuntu 13.3.0-6ubuntu2~24.04.1), GNU ld 2.42, x86_64; rebuilds the file bit for bit and checks RECEIPTS.sha256"),
      ("bytes in Lean", "Silmaril.Project.Formats.exampleExec (include_bytes), the bytes the project format elf.exec-x86 reads"),
      ("path policy", "the path column is the repository-relative path, as if `sqlelf examples/project-formats/example-exec.elf` ran from the repository root; SQLELF copies its argument into the column"),
      ("model", "SQLELF b6546b0 sections_generator with LIEF 0.17.6 (docs/projects/sqlelf.md); agreement with upstream is checked on fixtures, not proved")] }]

/-- Every SQLELF table (`Silmaril.Elf.Sqlelf.Schema`). Only `elf_sections` is exported, so the
others are absent from the export, not empty. -/
def allSchemas : List Silmaril.Elf.Sqlelf.Schema :=
  [.dynamicEntries, .headers, .instructions, .sections, .strings, .symbols, .relocations,
    .versionRequirements, .versionDefinitions, .dwarfDies, .dwarfDiesGraph, .dwarfDebugLines]

/-! ## JSON of values -/

def jn (n : Nat) : Json := toJson n
def js (s : String) : Json := toJson s

def hexOf (b : ByteArray) : String :=
  String.join (b.toList.map fun x =>
    let h := Nat.toDigits 16 x.toNat
    String.ofList (if h.length < 2 then '0' :: h else h))

def sha256Hex (b : ByteArray) : String :=
  String.join ((Silmaril.Crypto.SHA256.digest b.data.toList).map fun x =>
    let h := Nat.toDigits 16 x.toNat
    String.ofList (if h.length < 2 then '0' :: h else h))

/-- An `INTEGER` as a decimal string: JSON numbers lose precision above `2 ^ 53`. -/
def int64Json (x : Int64) : Json := js (toString x.toInt)

def encodingName : TextEncoding → String
  | .utf8 => "utf8" | .utf16le => "utf16le" | .utf16be => "utf16be"

/-- A cell: its storage class and value. Text that is valid UTF-8 shows as text, anything else
as its bytes. -/
def cellJson : SqlValue → Json
  | .null => Json.mkObj [("class", js "null")]
  | .integer x => Json.mkObj [("class", js "integer"), ("value", int64Json x)]
  | .real _ => Json.mkObj [("class", js "real"), ("value", Json.null)]
  | .text ⟨enc, b⟩ =>
    match enc, String.fromUTF8? b with
    | .utf8, some s => Json.mkObj [("class", js "text"), ("text", js s)]
    | _, _ => Json.mkObj [("class", js "text"), ("encoding", js (encodingName enc)), ("hex", js (hexOf b))]
  | .blob b => Json.mkObj [("class", js "blob"), ("size", jn b.size), ("hex", js (hexOf b))]

def overflowJson : Overflow → Json
  | .cell r c v => Json.mkObj [("kind", js "cell"), ("row", jn r), ("rowid", jn (r + 1)),
      ("column", js (columnName c)), ("value", js (toString v))]
  | .rowCount n => Json.mkObj [("kind", js "rowCount"), ("count", js (toString n))]

def summaryJson : Summary → Json
  | .invalid => Json.mkObj [("kind", js "invalid")]
  | .unsupported => Json.mkObj [("kind", js "unsupported")]
  | .overflow e => Json.mkObj [("kind", js "overflow"), ("reason", overflowJson e)]
  | .table ids => Json.mkObj [("kind", js "table"), ("rows", jn ids.length),
      ("rowids", Json.arr (ids.toArray.map fun | some k => int64Json k | none => Json.null))]

/-! ## Statements -/

def constName? (e : Expr) : Option Name :=
  match e.consumeMData with
  | .const n _ => some n
  | _ => none

/-- A literal `n : T` written with the standard instance `inst` (`OfNat.ofNat T n (inst n)`). -/
def ofNatLit? (T inst : Name) (e : Expr) : Option Nat := do
  let e := e.consumeMData
  guard (e.isAppOfArity ``OfNat.ofNat 3)
  guard ((e.getArg! 0).consumeMData.isConstOf T)
  let .lit (.natVal n) := (e.getArg! 1).consumeMData | none
  guard ((e.getArg! 2).consumeMData.getAppFn.isConstOf inst)
  pure n

def natLit? (e : Expr) : Option Nat := ofNatLit? ``Nat ``instOfNatNat e

def int64Lit? (e : Expr) : Option Int64 := do
  let n ← ofNatLit? ``Int64 ``Int64.instOfNat e
  guard (n < 2 ^ 63)
  pure (Int64.ofNat n)

def uint8Lit? (e : Expr) : Option UInt8 := do
  let n ← ofNatLit? ``UInt8 ``UInt8.instOfNat e
  guard (n < 256)
  pure n.toUInt8

/-- A column literal `c : Fin 6`, written `OfNat.ofNat (Fin 6) c (Fin.instOfNat …)`. -/
def finLit? (e : Expr) : Option (Fin 6) := do
  let e := e.consumeMData
  guard (e.isAppOfArity ``OfNat.ofNat 3)
  let T := (e.getArg! 0).consumeMData
  guard (T.isAppOfArity ``Fin 1 && natLit? (T.getArg! 0) == some 6)
  let .lit (.natVal n) := (e.getArg! 1).consumeMData | none
  guard ((e.getArg! 2).consumeMData.getAppFn.isConstOf ``Fin.instOfNat)
  if h : n < 6 then pure ⟨n, h⟩ else none

/-- A list literal's elements. -/
partial def listLit? (e : Expr) : Option (List Expr) :=
  let e := e.consumeMData
  -- long list literals elaborate to `have x := [..]; a :: b :: x`
  if let .letE _ _ v b _ := e then listLit? (b.instantiate1 v)
  else if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then (listLit? (e.getArg! 2)).map (e.getArg! 1 :: ·)
  else none

def byteArrayLit? (e : Expr) : Option ByteArray := do
  let e := e.consumeMData
  guard (e.isAppOfArity ``ByteArray.mk 1)
  let a := (e.getArg! 0).consumeMData
  guard (a.isAppOfArity ``List.toArray 2)
  let bs ← (← listLit? (a.getArg! 1)).mapM uint8Lit?
  pure ⟨bs.toArray⟩

/-- A cell literal: `text "…"`, `.integer k`, `.blob ⟨#[…]⟩` or `.null`. -/
def cellLit? (e : Expr) : Option SqlValue := do
  let e := e.consumeMData
  if e.isAppOfArity ``Silmaril.Elf.Sqlelf.SectionsSql.text 1 then
    let .lit (.strVal s) := (e.getArg! 0).consumeMData | none
    pure (text s)
  else if e.isAppOfArity ``SqlValue.integer 1 then
    pure (.integer (← int64Lit? (e.getArg! 0)))
  else if e.isAppOfArity ``SqlValue.blob 1 then
    pure (.blob (← byteArrayLit? (e.getArg! 0)))
  else if e.isConstOf ``SqlValue.null then pure .null
  else none

def optionInt64Lit? (e : Expr) : Option (Option Int64) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Option.some 2 then pure (some (← int64Lit? (e.getArg! 1)))
  else if e.isAppOfArity ``Option.none 1 then pure none
  else none

def summaryLit? (e : Expr) : Option Summary := do
  let e := e.consumeMData
  if e.isConstOf ``Summary.invalid then pure .invalid
  else if e.isConstOf ``Summary.unsupported then pure .unsupported
  else if e.isAppOfArity ``Summary.table 1 then
    pure (.table (← (← listLit? (e.getArg! 0)).mapM optionInt64Lit?))
  else if e.isAppOfArity ``Summary.overflow 1 then
    let r := (e.getArg! 0).consumeMData
    if r.isAppOfArity ``Overflow.cell 3 then
      pure (.overflow (.cell (← natLit? (r.getArg! 0)) (← finLit? (r.getArg! 1)) (← natLit? (r.getArg! 2))))
    else if r.isAppOfArity ``Overflow.rowCount 1 then
      pure (.overflow (.rowCount (← natLit? (r.getArg! 0))))
    else none
  else none

/-- What a theorem claims about the artifact's table. -/
inductive Claim where
  | summary (s : Summary)
  | row (rowid : Int64) (cells : List SqlValue)

/-- A theorem's statement: a claim, and whether the theorem proves it or its negation. -/
structure Statement where
  claim : Claim
  refutes : Bool

/-- Read a statement about the artifact `A`. Every other form is an error. -/
def Statement.ofType? (A : Artifact) (t : Expr) : Except String Statement := do
  let t := t.consumeMData
  let (eq, refutes) ←
    if t.isAppOfArity ``Ne 3 then
      pure (mkApp3 (.const ``Eq [1]) (t.getArg! 0) (t.getArg! 1) (t.getArg! 2), true)
    else if t.isAppOfArity ``Not 1 then pure ((t.getArg! 0).consumeMData, true)
    else pure (t, false)
  unless eq.isAppOfArity ``Eq 3 do
    throw s!"not an equation, its negation, or a closed statement: {t}"
  let lhs := (eq.getArg! 1).consumeMData
  let rhs := eq.getArg! 2
  let fileIs (pathArg FArg : Expr) : Except String Unit := do
    unless constName? pathArg == some (A.ns ++ `path) do throw s!"the path is not {A.ns ++ `path}: {pathArg}"
    unless constName? FArg == some (A.ns ++ `F) do throw s!"the file is not {A.ns ++ `F}: {FArg}"
  if lhs.isAppOfArity ``Claims.summary 2 then
    fileIs (lhs.getArg! 0) (lhs.getArg! 1)
    let some s := summaryLit? rhs | throw s!"the outcome is not a literal Summary: {rhs}"
    pure ⟨.summary s, refutes⟩
  else if lhs.isAppOfArity ``Claims.cellsAt? 3 then
    fileIs (lhs.getArg! 0) (lhs.getArg! 1)
    let some k := int64Lit? (lhs.getArg! 2) | throw s!"the rowid is not a literal: {lhs.getArg! 2}"
    let r := rhs.consumeMData
    unless r.isAppOfArity ``Option.some 2 do throw s!"the cells are not `some [literals]`: {rhs}"
    let some cs := (listLit? (r.getArg! 1)).bind (·.mapM cellLit?)
      | throw s!"the cells are not a list of cell literals: {rhs}"
    pure ⟨.row k cs, refutes⟩
  else throw s!"not a claim about summary or cellsAt?: {lhs}"

/-! ## Theorems of a module -/

structure Thm where
  decl : Name
  module : Name
  line : Option Nat
  axioms : Array Name
  /-- The statement, pretty-printed from the environment. -/
  statement : String
  /-- The declaration as written: its lines of the module's source file. -/
  source : String

def runCore {α : Type} (env : Environment) (x : CoreM α) : IO α := do
  let (a, _) ← x.toIO { fileName := "<sqlelf-pages>", fileMap := default } { env }
  pure a

def thmOf (env : Environment) (n : Name) (type : Expr) : IO Thm := do
  let axioms := (← runCore env (Lean.collectAxioms n)).qsort Name.lt
  let range ← runCore env do
    let r ← Lean.findDeclarationRanges? n
    pure (r.map fun r => (r.range.pos.line, r.range.endPos.line))
  let module := match env.getModuleIdxFor? n with
    | some i => env.header.moduleNames[i.toNat]!
    | none => .anonymous
  let statement ← runCore env do return toString (← (Lean.Meta.ppExpr type).run')
  let source ← match range with
    | some (a, b) => do
      let lines := (← IO.FS.readFile (System.FilePath.mk (module.toString.replace "." "/" ++ ".lean"))).splitOn "\n"
      pure ("\n".intercalate ((lines.drop (a - 1)).take (b + 1 - a)))
    | none => pure ""
  pure { decl := n, module, line := range.map (·.1), axioms, statement, source }

/-- The theorems of `mod`, in source order. -/
def theoremsOf (env : Environment) (mod : Name) : IO (Array (Thm × Expr)) := do
  let some idx := env.getModuleIdx? mod | throw (IO.userError s!"{mod} is not imported")
  let mut out := #[]
  for (n, ci) in env.constants.toList do
    unless env.getModuleIdxFor? n == some idx do continue
    let .thmInfo ti := ci | continue
    if n.isInternal then continue
    out := out.push (← thmOf env n ti.type, ti.type)
  pure (out.qsort fun a b => (a.1.line.getD 0) < (b.1.line.getD 0))

/-- The standard axioms of `policy.toml` (`standard = [...]`). -/
def policyStandard : IO (List Name) := do
  let txt ← IO.FS.readFile "policy.toml"
  let some line := (txt.splitOn "\n").find? (·.startsWith "standard = [")
    | throw (IO.userError "policy.toml: no `standard = [...]` line")
  let inner := ((line.drop "standard = [".length).takeWhile (· != ']')).toString
  let names := (inner.splitOn ",").map (fun s => (s.trimAscii.toString.replace "\"" "")) |>.filter (· ≠ "")
  if names.isEmpty then throw (IO.userError "policy.toml: empty standard axiom list")
  pure (names.map String.toName)

def thmJson (std : List Name) (t : Thm) (rel : Option String) (claim : Option Json) : Json :=
  let modFile := t.module.toString.replace "." "/" ++ ".lean"
  Json.mkObj ([
    ("decl", js t.decl.toString), ("short", js t.decl.getString!),
    ("module", js t.module.toString), ("file", js modFile),
    ("line", match t.line with | some l => jn l | none => Json.null),
    ("statement", js t.statement), ("source", js t.source),
    ("axioms", Json.arr (t.axioms.map (js ·.toString))),
    ("standardOnly", toJson (t.axioms.all std.contains)),
    ("checked", toJson true)] ++
    (match rel with | some r => [("relation", js r)] | none => []) ++
    (match claim with | some c => [("claim", c)] | none => []))

/-! ## The page of an artifact -/

def outcomeName : Summary → String
  | .invalid => "invalid" | .unsupported => "unsupported" | .overflow _ => "overflow" | .table _ => "table"

def columnsJson : Json :=
  Json.arr ((List.finRange 6).toArray.map fun i => Json.mkObj [("name", js (columnName i)),
    ("declaredType", Json.null), ("affinity", js "BLOB")])

/-- The identity checks of an artifact's bytes, returning the bytes read. -/
def checkBytes (A : Artifact) : IO ByteArray := do
  let file ← IO.FS.readBinFile A.path
  unless file.size == A.size do throw (IO.userError s!"{A.path}: {file.size} bytes, the module says {A.size}")
  let sum := sha256Hex file
  unless sum == A.sha256 do throw (IO.userError s!"{A.path}: SHA-256 {sum}, the module says {A.sha256}")
  unless file == A.bytes do throw (IO.userError s!"{A.path}: the file differs from the bytes in the environment")
  unless A.F == Silmaril.Elf.blobOf ⟨file⟩ do throw (IO.userError s!"{A.ns ++ `F} is not the blob of {A.path}")
  let name := (A.path.splitOn "/").getLast!
  let receipt ← IO.FS.readFile A.receipt
  unless (receipt.splitOn "\n").any (· == s!"{A.sha256}  {name}") do
    throw (IO.userError s!"{A.receipt} does not list {A.sha256}  {name}")
  pure file

def page (env : Environment) (std : List Name) (A : Artifact) : IO (Json × Json × ByteArray) := do
  let file ← checkBytes A
  let observed := summary A.path A.F
  let rowids := match observed with | .table ids => ids | _ => []
  let rows : List (Int64 × List SqlValue) ← rowids.mapM fun
    | some k => match cellsAt? A.path A.F k with
      | some cs => pure (k, cs)
      | none => throw (IO.userError s!"{A.slug}: rowid {k} has no cells")
    | none => throw (IO.userError s!"{A.slug}: a row has no rowid")
  -- the theorems and what each states
  let mut thms : Array Json := #[]
  let mut rowEvidence : Std.HashMap Int64 (Array String) := {}
  let mut outcomeEvidence : Array String := #[]
  for (t, ty) in ← theoremsOf env (A.ns ++ `Thms) do
    let st ← match Statement.ofType? A ty with
      | .ok s => pure s
      | .error e => throw (IO.userError s!"{t.decl}: {e}")
    let rel := if st.refutes then "refutes" else "proves"
    match st.claim with
    | .summary s =>
      if (s == observed) == st.refutes then
        throw (IO.userError s!"{t.decl}: {rel} an outcome, but the native run gives {(summaryJson observed).compress}")
      thms := thms.push (thmJson std t rel (some (Json.mkObj [("kind", js "summary"), ("outcome", summaryJson s)])))
      outcomeEvidence := outcomeEvidence.push t.decl.toString
    | .row k cs =>
      let obs := cellsAt? A.path A.F k
      if (obs == some cs) == st.refutes then
        throw (IO.userError s!"{t.decl}: {rel} the cells of rowid {k}, but the native run gives {(obs.map fun cs => Json.arr (cs.toArray.map cellJson)).getD Json.null |>.compress}")
      thms := thms.push (thmJson std t rel (some (Json.mkObj [("kind", js "row"), ("rowid", int64Json k),
        ("cells", Json.arr (cs.toArray.map cellJson))])))
      rowEvidence := rowEvidence.insert k ((rowEvidence.getD k #[]).push t.decl.toString)
  -- the meaning of the claims: conditional theorems, which mark nothing
  let mut meaning : Array Json := #[]
  for n in [``Claims.summary_eq_table_iff, ``Claims.cellsAt?_eq_some, ``Claims.cellsAt?_eq_some_section,
      ``Silmaril.Elf.Sqlelf.SectionsSql.ofBlob_snapshot, ``Silmaril.Elf.Sqlelf.SectionsSql.ofBlob_invalid_iff,
      ``Silmaril.Elf.Sqlelf.SectionsSql.ofBlob_overflow_iff, ``Silmaril.Elf.Sqlelf.SectionsSql.ofBlob_rows_nil] do
    let some (.thmInfo ti) := env.find? n | throw (IO.userError s!"{n} is not a theorem in the environment")
    meaning := meaning.push (thmJson std (← thmOf env n ti.type) none none)
  let rowsJson := rows.toArray.map fun (k, cs) => Json.mkObj [
    ("rowid", int64Json k), ("cells", Json.arr (cs.toArray.map cellJson)),
    ("evidence", Json.arr ((rowEvidence.getD k #[]).map js))]
  let others := allSchemas.filter (· != .sections) |>.map Silmaril.Elf.Sqlelf.Schema.tableName
  let j := Json.mkObj [
    ("schema", js "silmaril.sqlelf-pages.v1"), ("slug", js A.slug), ("title", js A.title),
    ("artifact", Json.mkObj [("path", js A.path), ("size", jn file.size), ("sha256", js A.sha256),
      ("blob", js s!"blob/{A.slug}.bin"), ("receipt", js A.receipt),
      ("bytesDecl", js "Silmaril.Project.Formats.exampleExec"), ("fileDecl", js (A.ns ++ `F).toString),
      ("pathDecl", js (A.ns ++ `path).toString)]),
    ("provenance", Json.arr (A.provenance.toArray.map fun (k, v) => Json.arr #[js k, js v])),
    ("standardAxioms", Json.arr (std.toArray.map (js ·.toString))),
    ("table", js tableName), ("columns", columnsJson),
    ("projection", js "Silmaril.Elf.Sqlelf.SectionsSql.ofBlob Silmaril.Elf.Sqlelf.SectionsSql.semantics"),
    ("outcome", summaryJson observed), ("outcomeEvidence", Json.arr (outcomeEvidence.map js)),
    ("rows", Json.arr rowsJson),
    ("otherTables", Json.mkObj [("status", js "not exported"), ("names", Json.arr (others.toArray.map js))]),
    ("theorems", Json.arr thms), ("meaning", Json.arr meaning)]
  let marked := rowsJson.filter fun r => r.getObjValD "evidence" != Json.arr #[]
  let ix := Json.mkObj [("slug", js A.slug), ("title", js A.title), ("path", js A.path),
    ("size", jn file.size), ("sha256", js A.sha256), ("table", js tableName),
    ("outcome", js (outcomeName observed)), ("rows", jn rows.length), ("rowsWithEvidence", jn marked.size),
    ("theorems", jn thms.size)]
  pure (j, ix, file)

def loadEnv : IO Environment := do
  Lean.initSearchPath (← Lean.findSysroot)
  importModules (artifacts.toArray.map (fun A => ({ module := A.ns ++ `Thms } : Import)) ++
    #[{ module := `Silmaril.Elf.Sqlelf.SectionsSql.Claims.Thms }]) {}

def generate : IO (List (String × Json) × List (String × ByteArray)) := do
  let env ← loadEnv
  let std ← policyStandard
  let mut files := []
  let mut blobs := []
  let mut index := #[]
  for A in artifacts do
    let (j, ix, b) ← page env std A
    files := files ++ [(s!"f/{A.slug}.json", j)]
    blobs := blobs ++ [(s!"blob/{A.slug}.bin", b)]
    index := index.push ix
  pure (("index.json", Json.mkObj [("schema", js "silmaril.sqlelf-pages.v1"), ("tables", Json.arr index)]) :: files, blobs)

def dir (out : String) : System.FilePath := System.FilePath.mk out / "elf" / "sqlelf"

def write (out : String) (files : List (String × Json)) (blobs : List (String × ByteArray)) : IO Unit := do
  for (rel, j) in files do
    let p := dir out / rel
    if let some d := p.parent then IO.FS.createDirAll d
    IO.FS.writeFile p j.compress
  for (rel, b) in blobs do
    let p := dir out / rel
    if let some d := p.parent then IO.FS.createDirAll d
    IO.FS.writeBinFile p b

def differences (out : String) (files : List (String × Json)) (blobs : List (String × ByteArray)) :
    IO (List String) := do
  let mut bad := []
  for (rel, j) in files do
    let p := dir out / rel
    let ok ← (do pure (match Json.parse (← IO.FS.readFile p) with | .ok g => g == j | .error _ => false)) <|> pure false
    unless ok do bad := bad ++ [p.toString]
  for (rel, b) in blobs do
    let p := dir out / rel
    let ok ← (do pure ((← IO.FS.readBinFile p) == b)) <|> pure false
    unless ok do bad := bad ++ [p.toString]
  pure bad

/-! ## Self-test -/

/-- Edits that `--verify` must reject: a cell changed, evidence moved to another row, axioms
hidden, an outcome changed, a statement made a refutation, and the other tables reported empty. -/
def tampers : List (String × String × (Json → Json)) :=
  let modArr (key : String) (f : Array Json → Array Json) (j : Json) : Json :=
    match j.getObjValD key with
    | .arr a => j.setObjVal! key (.arr (f a))
    | _ => j
  let f := "f/example-exec.json"
  [("cell changed", f, modArr "rows" fun a => a.modify 2 fun r =>
      r.setObjVal! "cells" (match r.getObjValD "cells" with
        | .arr cs => .arr (cs.modify 2 fun _ => Json.mkObj [("class", js "integer"), ("value", js "321")])
        | c => c)),
   ("evidence moved to another row", f, modArr "rows" fun a =>
      let e2 := (a[2]?.map (·.getObjValD "evidence")).getD Json.null
      a.modify 1 fun r => r.setObjVal! "evidence" e2),
   ("axioms hidden", f, modArr "theorems" fun a => a.modify 0 fun t => t.setObjVal! "axioms" (Json.arr #[])),
   ("outcome changed to an empty table", f, fun j => j.setObjVal! "outcome"
      (Json.mkObj [("kind", js "table"), ("rows", jn 0), ("rowids", Json.arr #[])])),
   ("proof turned into a refutation", f, modArr "theorems" fun a => a.modify 1 fun t => t.setObjVal! "relation" (js "refutes")),
   ("other tables reported empty", f, fun j => j.setObjVal! "otherTables"
      (Json.mkObj [("status", js "empty"), ("names", Json.arr #[])]))]

/-- `bs` with the `w` bytes at `o` replaced by `v`, little-endian. -/
def setLE (bs : List Nat) (o w v : Nat) : List Nat :=
  bs.take o ++ Silmaril.Elf.CAbi.Bridge.Fixtures.le v w ++ bs.drop (o + w)

/-- The outcomes of the fixture variants of `SectionsSql.Tests`, run natively: each kind of
outcome is reached and has its own JSON. -/
def fixtureOutcomes : IO Nat := do
  let fixture := Silmaril.Elf.CAbi.Bridge.Fixtures.fixture
  let fixtureWith := Silmaril.Elf.CAbi.Bridge.Fixtures.fixtureWith
  let cases : List (String × List Nat × Json) := [
    ("four sections", fixture, summaryJson (.table [some 1, some 2, some 3, some 4])),
    ("no section table", setLE (setLE (setLE fixture 40 8 0) 60 2 0) 62 2 0, summaryJson (.table [])),
    ("bad magic", setLE fixture 1 3 0x5a5958, summaryJson .invalid),
    ("sh_offset 2^63", setLE fixture (152 + 64 + 24) 8 (2 ^ 63), summaryJson (.overflow (.cell 1 2 (2 ^ 63)))),
    ("unknown section type", fixtureWith 0x12345 64 56 1, summaryJson .unsupported)]
  let mut failed := 0
  let mut seen : List Json := []
  for (what, bs, want) in cases do
    let got := summaryJson (summary "/fixture.elf" (Silmaril.Elf.CAbi.Bridge.Fixtures.blob bs))
    if got != want then
      IO.eprintln s!"sqlelf-pages --self-test: {what}: {got.compress}, expected {want.compress}"; failed := failed + 1
    if seen.contains got then
      IO.eprintln s!"sqlelf-pages --self-test: {what}: outcome JSON not distinct"; failed := failed + 1
    seen := got :: seen
  pure failed

/-- Statements the reader must reject, built from the artifact's own constants. -/
def statementRejections : IO Nat := do
  let some A := artifacts.head? | return 1
  let int64 (n : Nat) := mkApp3 (.const ``OfNat.ofNat [0]) (.const ``Int64 []) (mkRawNatLit n)
    (mkApp (.const ``Int64.instOfNat []) (mkRawNatLit n))
  let cellsTy := mkApp (.const ``List [0]) (.const ``SqlValue [])
  let optTy := mkApp (.const ``Option [0]) cellsTy
  let row (p F : Name) (k : Expr) := mkApp3 (.const ``Claims.cellsAt? []) (.const p []) (.const F []) k
  let someNil := mkApp2 (.const ``Option.some [0]) cellsTy (mkApp (.const ``List.nil [0]) (.const ``SqlValue []))
  let eq (l r : Expr) := mkApp3 (.const ``Eq [1]) optTy l r
  let p := A.ns ++ `path
  let F := A.ns ++ `F
  let cases : List (String × Expr) := [
    ("another file", eq (row p ``Silmaril.Elf.Sqlelf.SectionsSql.ExampleExec.path (int64 1)) someNil),
    ("another path", eq (row F F (int64 1)) someNil),
    ("a rowid that is not a literal", eq (row p F (.const ``Int64.maxValue [])) someNil),
    ("a rowid of 2 ^ 63", eq (row p F (int64 (2 ^ 63))) someNil),
    ("cells that are not literals", eq (row p F (int64 1)) (mkApp2 (.const ``Option.some [0]) cellsTy (.const ``List.nil [0]))),
    ("a hypothesis", .forallE `h (mkConst ``True) (eq (row p F (int64 1)) someNil) .default)]
  let mut failed := 0
  for (what, t) in cases do
    if let .ok _ := Statement.ofType? A t then
      IO.eprintln s!"sqlelf-pages --self-test: accepted a statement with {what}"; failed := failed + 1
  pure failed

def main (args : List String) : IO UInt32 := do
  match args with
  | [out] =>
    let (files, blobs) ← generate
    write out files blobs
    IO.println s!"sqlelf-pages: wrote {files.length + blobs.length} files under {dir out}"
    pure 0
  | ["--verify", out] =>
    let (files, blobs) ← generate
    let bad ← differences out files blobs
    for p in bad do IO.eprintln s!"sqlelf-pages: {p} differs from the checked theorems"
    if bad.isEmpty then IO.println "sqlelf-pages: verified"; pure 0 else pure 1
  | ["--self-test", out] =>
    let (files, blobs) ← generate
    write out files blobs
    unless (← differences out files blobs).isEmpty do
      IO.eprintln "sqlelf-pages --self-test: freshly written pages differ"; return 1
    let mut failed := (← fixtureOutcomes) + (← statementRejections)
    for (what, rel, edit) in tampers do
      let some (_, j) := files.find? (·.1 == rel) | IO.eprintln s!"no {rel}"; return 1
      let p := dir out / rel
      let j' := edit j
      if j' == j then IO.eprintln s!"sqlelf-pages --self-test: edit '{what}' changed nothing"; failed := failed + 1
      IO.FS.writeFile p j'.compress
      if (← differences out files blobs).isEmpty then
        IO.eprintln s!"sqlelf-pages --self-test: --verify accepted a tampered page ({what})"; failed := failed + 1
      IO.FS.writeFile p j.compress
    unless (← differences out files blobs).isEmpty do failed := failed + 1
    if failed == 0 then
      IO.println s!"sqlelf-pages --self-test: ok (5 outcome fixtures, 6 statements rejected, {tampers.length} edits rejected)"; pure 0
    else pure 1
  | _ => IO.eprintln "usage: sqlelf-pages OUTDIR | sqlelf-pages --verify OUTDIR | sqlelf-pages --self-test OUTDIR"; pure 2

end SqlelfPages

def main (args : List String) : IO UInt32 := SqlelfPages.main args
