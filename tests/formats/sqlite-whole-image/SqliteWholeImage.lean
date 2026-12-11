module
import Batteries.Data.Except
import Lean.Data.Json
import Silmaril.Formats.Sqlite.File.LeafCatalog.Defs
import Silmaril.Formats.Sqlite.Integrity.Rootless.Reference

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Integrity

private def orderNames : List String :=
  ["b", "c", "d", "e", "Mix_38", "Mix_0", "café"] ++ (List.range 257).map (fun n => s!"T_{n}")

/-- The four canonical stock declarations in the multi-index control.
This is a test whitelist. Keep representation checks on the STRICT rows. -/
private def stockColumns (t : TableDef) : Option (List File.LeafCatalog.Column) :=
  match t.name, t.arity with
  | "t", 3 => some [⟨"id", .integer, false, true⟩, ⟨"x", .int, false, false⟩,
      ⟨"y", .integer, false, false⟩]
  | "u", 2 => some [⟨"x", .int, false, false⟩, ⟨"y", .real, false, false⟩]
  | "z", 3 => some [⟨"s", .text, false, false⟩, ⟨"a", .any, false, false⟩,
      ⟨"b", .blob, false, false⟩]
  | "w", 1 => some [⟨"x", .int, false, false⟩]
  | _, _ => none

private def schema : Report.Schema where
  interp := fun
    | "CREATE TABLE t(id INTEGER PRIMARY KEY,v INTEGER NOT NULL)" =>
      some (.table ⟨"t", 2, some 0, [1], [1], []⟩)
    | "CREATE TABLE a(id INTEGER PRIMARY KEY,v INTEGER NOT NULL)" =>
      some (.table ⟨"a", 2, some 0, [1], [1], []⟩)
    | "CREATE INDEX av ON a(v)" => some (.index ⟨"av", "a", [1], false⟩)
    | "CREATE TABLE t(id INTEGER PRIMARY KEY,v INTEGER,w INTEGER CHECK(w>0),payload)" =>
      some (.table ⟨"t", 4, some 0, [1,2], [], []⟩)
    | "CREATE INDEX tv ON t(v,v,v,v,v,v,v,v,v,v,v,v,v,v)" =>
      some (.index ⟨"tv", "t", List.replicate 14 1, false⟩)
    | "CREATE INDEX tv ON t(v)" => some (.index ⟨"tv", "t", [1], false⟩)
    | "CREATE INDEX tv ON t(w)" => some (.index ⟨"tv", "t", [2], false⟩)
    | "CREATE UNIQUE INDEX tv ON t(v)" => some (.index ⟨"tv", "t", [1], true⟩)
    | "CREATE INDEX cv ON c(v)" => some (.index ⟨"cv", "c", [1], false⟩)
    | "CREATE INDEX ax ON a(v)" => some (.index ⟨"ax", "a", [1], false⟩)
    | "CREATE INDEX cx ON c(v)" => some (.index ⟨"cx", "c", [1], false⟩)
    | "CREATE UNIQUE INDEX au ON a(v)" => some (.index ⟨"au", "a", [1], true⟩)
    | "CREATE UNIQUE INDEX cu ON c(v)" => some (.index ⟨"cu", "c", [1], true⟩)
    | "CREATE TABLE \"t\"(\"id\" INTEGER PRIMARY KEY, \"x\" INT, \"y\" INTEGER) STRICT" =>
      some (.table ⟨"t", 3, some 0, [0,1,2], [], []⟩)
    | "CREATE TABLE \"u\"(\"x\" INT, \"y\" REAL) STRICT" =>
      some (.table ⟨"u", 2, none, [0], [], []⟩)
    | "CREATE TABLE \"z\"(\"s\" TEXT, \"a\" ANY, \"b\" BLOB) STRICT" =>
      some (.table ⟨"z", 3, none, [], [], []⟩)
    | "CREATE TABLE \"w\"(\"x\" INT) STRICT" => some (.table ⟨"w", 1, none, [0], [], []⟩)
    | "CREATE UNIQUE INDEX \"tz\" ON \"t\"(\"x\", \"y\")" => some (.index ⟨"tz", "t", [1,2], true⟩)
    | "CREATE INDEX \"ta\" ON \"t\"(\"y\")" => some (.index ⟨"ta", "t", [2], false⟩)
    | "CREATE INDEX \"ub\" ON \"u\"(\"x\")" => some (.index ⟨"ub", "u", [0], false⟩)
    | sql => do
      let name ← orderNames.find? fun n => sql == s!"CREATE TABLE {n}(id INTEGER PRIMARY KEY,v INTEGER NOT NULL)"
      return .table ⟨name, 2, some 0, [1], [1], []⟩
  columnNames := fun t =>
    if let some cols := stockColumns t then cols.map (·.name)
    else if t.arity = 2 then ["id", "v"] else ["id", "v", "w", "payload"]
  constraints := fun t r =>
    if let some cols := stockColumns t then
      let fits := cols.length == r.values.length && (cols.zip r.values).all fun (col, value) =>
        if col.rowidAlias then value == .integer r.rowid else (col.read? r.rowid value).isSome
      if fits then some true else none
    else if t.arity = 2 then some true
    else match (r.values[2]? : Option Value) with
      | some .null => some true
      | some (.integer n) => some (n > 0)
      | _ => none

private def reason : WholeImage.Stop → String
  | .tree _ (.limit _) => "limit"
  | .unsupported message => message
  | e => reprStr e

private def views (trace : List Report.Issue) (p : Profile) : Lean.Json :=
  let n := (Report.project p trace).length
  let limits := if n ≤ 31 then List.range (n + 2)
    else [0, 1, 2, 3, 4, 29, 30, 31, 99, 100, 101, n - 1, n, n + 1]
  let caps := limits.map fun k => (toString k, Report.Budget.limited k)
  Lean.Json.mkObj ((("all", .unlimited) :: caps).map fun (name, b) =>
    let v := Report.observe p b trace
    (name, Lean.Json.mkObj [("rows", Lean.toJson v.rows), ("total", Lean.toJson v.total),
      ("truncated", Lean.toJson v.truncated)]))

private def checkSnapshot (file : Bytes) (allocation : Option WholeImage.TableOrder.Allocation) : Lean.Json :=
  match WholeImage.read file with
  | .error why => Lean.Json.mkObj [("physicalStop", Lean.toJson (reason why))]
  | .ok s =>
    let indexes := s.forest.trees.filter fun t => t.family == .index
    let interiors := (indexes.flatMap (·.tree.pagesEvidence)).filter (·.kind.isInterior)
    let physical := [
      ("claims", Lean.toJson (s.claims.trees.map (·.root))),
      ("pages", Lean.toJson s.free.image.pageCount),
      ("free", Lean.toJson s.free.image.header.freelistCount),
      ("mapped", Lean.toJson s.free.image.header.autoVacuum),
      ("overflow", Lean.toJson (s.claims.chains.flatMap (·.pages)).length),
      ("indexInterior", Lean.toJson (interiors.map (·.header.cellCount)).sum),
      ("indexRecords", Lean.toJson (indexes.map fun a => a.entries.length).sum)]
    match WholeImage.inspect schema s allocation with
    | .error why =>
      let stable := [Profile.quick, .full].all fun p =>
        [Report.Budget.limited 1, .unlimited].all fun b =>
          WholeImage.run schema file p b {} allocation == .error why
      let message := if stable then reason why else "lost logical stop"
      Lean.Json.mkObj (("logicalStop", Lean.toJson message) :: physical)
    | .ok c =>
      let modeled := match allocation with
        | none => []
        | some a =>
          let items := (WholeImage.catalogItems schema s.forest.objects).toOption.getD []
          let t := WholeImage.TableOrder.traverse a (WholeImage.TableOrder.pairs items)
          [("buckets", Lean.toJson t.size),
           ("slots", Lean.toJson (t.slots.map fun slot => (slot.map (·.2.root)).getD 1))]
      if (WholeImage.run schema file .full (.limited 1) {} allocation).toOption !=
          some (Report.observe .full (.limited 1) c.trace)
      then Lean.Json.mkObj [("logicalStop", Lean.toJson "run disagrees with snapshot")]
      else Lean.Json.mkObj (physical ++ modeled ++ [
        ("bindings", Lean.toJson (c.tables.flatMap fun t =>
          (t.spec.name, t.claim.root) :: t.indexes.map (fun i => (i.spec.name, i.claim.root)))),
        ("quick_check", views c.trace .quick), ("integrity_check", views c.trace .full)])

/-- Only for the view controls. The Python harness checks the live roots
against EXPLAIN. Supplying them here does not admit the catalog. -/
private def mapControl (file : Bytes) : Except String Lean.Json := do
  let free ← (Freelist.admitBytes file).mapError reprStr
  let trees ← [1, 3, 4, 5, 6].mapM fun r => do
    let t ← (WholeImage.readTree free.image {} r).mapError reprStr
    return t.assembly
  let edges := WholeImage.edgesOf trees
  let some right := ((edges 4).filter (·.parent == 4)).getLast?
    | throw "missing index children"
  let status : WholeImage.Stop → Except String String := fun
    | .catalog => .ok "catalog"
    | .pointerMap (.entry ⟨4, ⟨.root, 0⟩⟩ (some ⟨.free, 0⟩)) => .ok "root"
    | .pointerMap (.entry ⟨n, ⟨.btreeChild, 4⟩⟩ (some ⟨.btreeChild, 3⟩)) =>
      if n == right.child then .ok "child" else .error "unexpected child"
    | other => .error (reprStr other)
  let strict ← match WholeImage.checkOwnership free (trees.map (·.treeClaim))
      (trees.flatMap (·.overflowClaims)) edges with
    | .ok () => pure "owned"
    | .error e => status e
  let verdict := fun p b => match WholeImage.run schema file p b with
    | .ok ⟨[], 0⟩ => .ok "pass"
    | .ok v => .error (reprStr v)
    | .error e => status e
  let full ← verdict .full .unlimited
  for p in [Profile.quick, .full] do
    for b in [Report.Budget.limited 1, .unlimited] do
      unless (← verdict p b) == full do throw "inconsistent control verdicts"
  return Lean.Json.mkObj [("child", Lean.toJson right.child), ("strict", Lean.toJson strict),
    ("run", Lean.toJson full)]

private def accepted (r : SchemaRow) : Bool :=
  match r.type, r.name, r.tableName, r.sql with
  | "view", "vt", "vt", "CREATE VIEW vt AS SELECT v FROM t" => true
  | "view", "vv", "vv", "CREATE VIEW vv AS SELECT 1" => true
  | "trigger", "tr", "t", "CREATE TRIGGER tr AFTER INSERT ON t BEGIN SELECT 1; END" => true
  | _, _, _, _ => false

private def rootlessControl (file : Bytes) : IO Lean.Json := do
  let policy : Rootless.Schema := ⟨schema, accepted⟩
  let limits : BTree.Wire.Tree.Limits := {maxPages := 0}
  match Rootless.run policy file .full .unlimited limits,
      Rootless.Reference.run policy file .quick (.limited 1) limits with
  | .error (.tree 1 (.limit .pageLimit)), .error (.tree 1 (.limit .pageLimit)) => pure ()
  | _, _ => throw (IO.userError "lost reader limit")
  let strict := Rootless.scan policy file
  let reference := Rootless.Reference.scan policy file
  let budgets := [("all", Report.Budget.unlimited), ("default", .limited Report.defaultLimit)] ++
    (List.range 5).map fun n => (toString n, .limited n)
  let mut result := []
  match strict with
  | .error e => result := [("strictStop", Lean.toJson (reason e))]
  | .ok c =>
    result := [("claims", Lean.toJson (c.source.claims.trees.map (·.root)))]
    if c.source.cells.any (fun cell => (Rootless.declaration? cell).isSome) then
      match Rootless.inspect {stored := schema} c.source with
      | .error (.unsupported "rootless declaration") => pure ()
      | _ => throw (IO.userError "missing declaration policy accepted")
      match WholeImage.run schema file .full .unlimited with
      | .error .catalog => pure ()
      | _ => throw (IO.userError "legacy rootless gate changed")
  match reference with
  | .error e => result := ("referenceStop", Lean.toJson (reason e)) :: result
  | .ok t =>
    result := ("roots", Lean.toJson t.roots) ::
      ("hidden", Lean.toJson (t.findings.length - t.visible.length)) :: result
  for (key, p) in [("quick_check", Profile.quick), ("integrity_check", .full)] do
    let mut observations := []
    for (limit, b) in budgets do
      let a := strict.map fun c => Report.observe p b c.logical.trace
      let d := reference.map (Rootless.Reference.observe p b)
      if limit == "1" || limit == "all" then
        unless Rootless.run policy file p b == a && Rootless.Reference.run policy file p b == d do
          throw (IO.userError "one-shot and reused observations disagree")
      observations := (limit, Lean.Json.mkObj [
        ("strict", Lean.toJson (a.toOption.map (·.rows))),
        ("reference", Lean.toJson (d.toOption.map Rootless.Reference.rows))]) :: observations
    result := (key, Lean.Json.mkObj observations) :: result
  return Lean.Json.mkObj result

public def main (args : List String) : IO Unit := do
  if let ["--rootless", path] := args then
    let result ← rootlessControl ⟨← IO.FS.readBinFile path⟩
    IO.println result.compress
    return
  if let ["--map-control", path] := args then
    let result ← IO.ofExcept (mapControl ⟨← IO.FS.readBinFile path⟩)
    IO.println result.compress
    return
  let (path, allocation) ← match args with
    | [path] => pure (path, none)
    | ["--allocation", count, path] => do
      let some n := count.toNat? | throw (IO.userError "expected a denial count, or zero for success")
      let a : WholeImage.TableOrder.Allocation := if n == 0 then .success else ⟨[n]⟩
      pure (path, some a)
    | _ => throw (IO.userError "expected a closed database fixture")
  let file : Bytes := ⟨← IO.FS.readBinFile path⟩
  match WholeImage.run schema file .full .unlimited {maxPages := 0} allocation with
  | .error (.tree 1 (.limit .pageLimit)) => pure ()
  | _ => throw (IO.userError "expected a page limit stop")
  IO.println (checkSnapshot file allocation).compress
