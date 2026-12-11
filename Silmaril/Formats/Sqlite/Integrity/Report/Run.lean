module
public import Silmaril.Formats.Sqlite.Integrity.Report.Defs
public import Silmaril.Formats.Sqlite.Integrity.Decoder.Defs
public import Silmaril.Formats.Sqlite.Integrity.Integrated.Defs

/-! Report producer for the two merged integrity readers. See README.md for
the schema trust boundary, supported ordering and byte admission policy. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Report

/-- SQL interpretation plus column spellings and the result of the table's
CHECK constraints. SQL NULL satisfies CHECK. Return none for unknown semantics. -/
structure Schema where
  interp : Interpretation
  columnNames : TableDef → List String
  constraints : TableDef → Row → Option Bool := fun _ _ => some true

structure IndexData where
  spec : IndexDef
  claim : Ownership.TreeClaim
  entries : List Key

structure TableData where
  spec : TableDef
  claim : Ownership.TreeClaim
  rows : List Row
  indexes : List IndexData

/-- For admitted ascending integer/NULL indexes the successor is the next
entry in cell order. SQLite skips the null test for declared NOT NULL keys. -/
def indexIssues (table : TableDef) (idx : IndexData) (row : Row) (ordinal : Nat) : List Issue :=
  let cols := idx.spec.columns
  let entry := expectedEntry cols row
  match idx.entries.dropWhile (fun actual => some actual != entry) with
  | [] => [.missing idx.spec.name ordinal]
  | _ :: next :: _ =>
    let nullableNull := cols.any fun i =>
      !table.notNull.contains i && row.values[i]? == some .null
    if idx.spec.unique && !nullableNull && some (next.take cols.length) == keyOf cols row
    then [.duplicate idx.spec.name ordinal] else []
  | [_] => []

def countIssues (table : TableData) : List Issue :=
  table.indexes.filterMap fun idx =>
    if table.rows.length = idx.entries.length then none else some (.count idx.spec.name)

def rowIssues (schema : Schema) (table : TableData) : Except Stop (List Issue) := do
  let names := schema.columnNames table.spec
  unless names.length = table.spec.arity do throw (.unsupported "column names")
  let groups ← (table.rows.zipIdx 1).mapM fun (row, ordinal) => do
    let nulls := names.zipIdx.filterMap fun (name, i) =>
      if table.spec.notNull.contains i && row.values[i]? == some .null then
        some (Issue.notNull table.spec.name name ordinal) else none
    let some holds := schema.constraints table.spec row | throw (.unsupported "CHECK expression")
    let checks := if holds then [] else [Issue.check table.spec.name ordinal]
    return nulls ++ checks ++ table.indexes.flatMap (fun idx => indexIssues table.spec idx row ordinal)
  return groups.flatten

/-- Tables and explicit indexes arrive in schema row order. In a fresh
connection, before tblHash rehashes, both linked lists prepend new members. -/
def collect (schema : Schema) (frame : Ownership.Frame) (catalog : Ownership.TreeClaim)
    (tables : List TableData) (scope : Option String) : Except Stop (List Issue) := do
  let selected ← match scope with
    | none =>
      if tables.length ≥ 4 then throw (.unsupported "schema hash order")
      else pure tables.reverse
    | some name =>
      if SameName name "sqlite_schema" ∨ SameName name "sqlite_master" then pure []
      else match tables.find? (fun t => decide (SameName t.spec.name name)) with
        | some t => pure [t]
        | none => throw (.noSuchTable name)
  let trees := selected.flatMap fun t => t.claim :: t.indexes.map (·.claim)
  let roots := if scope.isNone || selected.isEmpty then trees ++ [catalog] else trees
  let claims : Ownership.Claims := ⟨roots, [], ⟨[], []⟩⟩
  let problems := if scope.isNone then Ownership.scan frame claims else
    (claims.pages.foldl (Ownership.visit frame) (Ownership.initialMarks frame, [])).2.reverse
  -- A repeated subtree can change OP_IntegrityCk's counts and message context.
  if !problems.isEmpty && (roots.any (fun r => !r.pages.isEmpty) ||
      selected.any (fun t => !t.indexes.isEmpty)) then
    throw (.unsupported "ownership context or index counts")
  let rows ← selected.mapM (rowIssues schema)
  return problems.map Issue.ownership ++ selected.flatMap countIssues ++ rows.flatten

def leafTable (db : Database) (objs : List Object) (t : Object × TableDef) : TableData :=
  let indexes := (indexesOf objs).reverse.filter fun idx => decide (SameName idx.2.table t.2.name)
  ⟨t.2, ⟨t.1.row.rootPage, []⟩, tableRows db t, indexes.map fun idx =>
    ⟨idx.2, ⟨idx.1.row.rootPage, []⟩, indexEntries db idx⟩⟩

/-- Ownership is checked for the selected roots, separately from catalog
admission. Refuse unordered or misshapen indexes before using list search. -/
def leafTrace (schema : Schema) (db : Database) (frame : Ownership.Frame)
    (scope : Option String) : Except Stop (List Issue) := do
  if let some gap := physicalGap? db then throw (.unsupported (reprStr gap))
  if let some failure := physicalFailure? {} db then throw (.unsupported (reprStr failure))
  if let some gap := logicalGap? schema.interp db then throw (.unsupported (reprStr gap))
  let objs := objects schema.interp db
  unless decide (∃ leaf ∈ db.leaf? 1, leaf.kind = .table) &&
      decide (objs.map fun obj => nameKey obj.row.name).Nodup &&
      objs.all (fun obj => decide obj.Agrees && obj.row.rootPage > 1 &&
        (db.leaf? obj.row.rootPage).any (fun leaf => leaf.kind == obj.definition.kind)) do
    throw (.unsupported "catalog")
  for idx in indexesOf objs do
    unless (indexTable? objs idx.1).isSome && indexOrderOk db idx &&
        (indexEntries db idx).all (fun key =>
          key.length == idx.2.columns.length + 1 && key.getLast? != some ⊥) do
      throw (.unsupported "index shape or order")
  collect schema frame ⟨1, []⟩ ((tablesOf objs).map (leafTable db objs)) scope

def treeTrace (schema : Schema) (e : Integrated.Extraction)
    (scope : Option String) : Except Stop (List Issue) := do
  let objs := e.objects schema.interp
  unless decide (objs.map fun obj => nameKey obj.row.name).Nodup &&
      objs.all (fun obj => decide obj.Agrees && obj.row.rootPage > 1) &&
      decide (∀ t ∈ e.trees, ∀ node ∈ Integrated.nodesOf t,
        Integrated.Covered e.header.usableSize node.2) do
    throw (.unsupported "catalog or interior coverage")
  let tables := (e.tableTrees schema.interp).map fun ((_, spec), tree) =>
    TableData.mk spec (Integrated.treeClaim tree) ((Integrated.rowsOf tree).map spec.row) []
  collect schema e.frame (Integrated.treeClaim e.schema) tables scope

/-- The proof fields prevent use of unrelated decoded data for a whole-file pass. -/
inductive Source (schema : Schema) (file : Bytes) where
  | leaf (db : Database) (frame : Ownership.Frame) (h : Realizes file db)
  | trees (e : Integrated.Extraction) (h : Integrated.extract? schema.interp file = .ok e)

def read (schema : Schema) (file : Bytes) : Except Stop (Source schema file) := do
  let some image := File.parse? file | throw (.unsupported "image")
  let some db := decode? file | throw (.unsupported "decoder")
  if db.pages.any (fun page => decide page.IsInterior) then
    match h : Integrated.extract? schema.interp file with
    | .ok e => return .trees e h
    | .error gap => throw (.unsupported (reprStr gap))
  else
    let frame := Ownership.Frame.ofImage image
    unless frame.pageCount = db.header.pageCount ∧ frame.Admitted do
      throw (.unsupported "frame")
    if h : Realizes file db then return .leaf db frame h
    else throw (.unsupported "realization")

def Source.trace {schema : Schema} {file : Bytes} (scope : Option String) :
    Source schema file → Except Stop (List Issue)
  | .leaf db frame _ => leafTrace schema db frame scope
  | .trees e _ => treeTrace schema e scope

/-- Audit a prospective whole-file pass with the existing verified checker.
Extra constraints may reject a file the older checker would accept. -/
def Source.accepts {schema : Schema} {file : Bytes} (s : Source schema file) (p : Profile) : Bool :=
  match s with
  | .leaf db _ _ => decide (check p {} schema.interp db = .pass)
  | .trees e _ => (Integrated.failure? p schema.interp e).isNone

def Source.audit {schema : Schema} {file : Bytes} (s : Source schema file)
    (scope : Option String) (xs : List Issue) : Except Stop (List Issue) :=
  if scope.isSome || ((!(project .quick xs).isEmpty || s.accepts .quick) &&
      (!xs.isEmpty || s.accepts .full)) then .ok xs
  else .error (.unsupported "whole-file verdict disagreement")

/-- Diagnostic limits never control extraction. The optional byte allowance
is a preflight resource bound, independent of all visible error counts. -/
def unlimited (schema : Schema) (file : Bytes) (scope : Option String := none)
    (maxBytes : Option Nat := none) : Except Stop (List Issue) :=
  if maxBytes.any (· < file.length) then .error (.exhausted file.length)
  else match read schema file with
    | .error e => .error e
    | .ok s => match s.trace scope with
      | .error e => .error e
      | .ok xs => s.audit scope xs

def run (schema : Schema) (file : Bytes) (p : Profile) (req : Request := {})
    (maxBytes : Option Nat := none) : Result :=
  (unlimited schema file req.table maxBytes).map (observe p req.budget)

/-- A complete successful scan with no violations of the selected profile. -/
def Spec (schema : Schema) (file : Bytes) (scope : Option String) (p : Profile) : Prop :=
  ∃ xs, unlimited schema file scope = .ok xs ∧ Clean p xs

/-- Existing independently specified integrity predicates on the two readers. -/
def WholeSpec (schema : Schema) (file : Bytes) (p : Profile) : Prop :=
  (∃ db, Realizes file db ∧ p.Spec {} schema.interp db) ∨ Integrated.Spec p schema.interp file

end Silmaril.Formats.Sqlite.Integrity.Report
