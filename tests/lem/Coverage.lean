module

import Lean.Data.Json
import Silmaril.Logic.Lem.Library.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Adapter.Defs
import Silmaril.Logic.Lem.Library.Tests
meta import Silmaril.Logic.Lem.Library.Tests

/-! Run the actual file linker over each root and its reachable dependencies. -/

open Silmaril.Logic.Lem Elaboration Library
open Lean (Json toJson)
local instance : Core.TypeModel := Core.TypeModel.unit

private abbrev Corpus := List (String × Check Surface.File)

private def dependencyFile (corpus : Corpus) (fromFile name : String) : Option String := do
  let c :: cs := name.toList | none
  let file := String.ofList (c.toLower :: cs) ++ ".lem"
  let dir := (System.FilePath.mk fromFile).parent.getD "."
  [(dir / file).toString, "library/" ++ file].find? fun p => (corpus.lookup p).isSome

-- Visit each path once. Leave missing names and cycles for the actual linker to diagnose.
private def closure (corpus : Corpus) (root : String) : List String := Id.run do
  let mut queue := #[root]
  for i in [:corpus.length] do
    let some path := queue[i]? | break
    if let some (.ok f) := corpus.lookup path then
      for name in dependencies f do
        if let some p := dependencyFile corpus path name then
          unless queue.contains p do queue := queue.push p
  return queue.toList

private def failure (phase : String) (e : Surface.Diagnostic) : Json :=
  Json.mkObj [("phase", toJson phase), ("file", toJson e.span.start.file),
    ("line", toJson e.span.start.line), ("column", toJson e.span.start.column),
    ("message", toJson e.message)]

private def values {w : World} (claims : List (Claim w)) : List (Key × Bool) :=
  claims.map fun c => (c.key, c.run)

-- An installation records what actually reached the linked world. The
-- target-specific inventory below lists candidates even on blocked files.
private def installation : Job → Option Json
  | .install s d p => some (Json.mkObj [
      ("file", toJson d.span.start.file), ("line", toJson d.span.start.line),
      ("scope", toJson s.path), ("values", toJson p.values),
      ("types", toJson (p.types.map (·.name))), ("metadata", toJson p.metadata)])
  | _ => none

private def outcome {t reg w inputs} (r : Check (Build t reg w inputs)) : Json :=
  match r with
  | .error e => failure "link" e
  | .ok b => Json.mkObj [("phase", toJson "ok"), ("order", toJson (b.order.map (·.filename))),
      ("jobs", toJson b.files.jobs.length), ("claims", toJson (values b.claims)),
      ("installations", toJson (b.files.jobs.filterMap installation))]

private def link (corpus : Corpus) (target : Surface.Target) (paths : List String) : Json := Id.run do
  let blocked := fun phase err =>
    let diagnostic := failure phase err
    Json.mkObj [("plain", diagnostic), ("standard", diagnostic)]
  let mut files := []
  for path in paths do
    match corpus.lookup path with
    | none => panic! "path missing from input corpus"
    | some (.error e) => return blocked "parse" e
    | some (.ok f) => files := f :: files
  files := files.reverse
  if let .error e := validateInputs files then
    return blocked "inputs" e
  return Json.mkObj [
    ("plain", outcome (linkFiles target files)),
    ("standard", outcome (linkFilesWith (Library.Adapter.rules target .unit)
      (Scalar.types .unit) (Library.Adapter.standard target .unit) files))]

private def kind : Surface.ClaimKind → String
  | .assertion => "assert" | .theorem => "theorem" | .lemma => "lemma"

private def boundNames (t : Surface.Target) (d : Surface.Decl) : List String :=
  if active t d.val then
    match d.val with
    | .value _ => (inactiveBindings d.val).getD []
    | _ => []
  else []

-- Lexical inventory only. Having a body or a backend representation is not a proof.
private partial def inventory (t : Surface.Target) (scope : Key) (ds : List Surface.Decl) :
    List Json := Id.run do
  let bound := ds.flatMap (boundNames t)
  let mut rows := #[]
  for d in ds do
    unless active t d.val do continue
    let site := fun (what : String) (xs : Key) => Json.mkObj
      [("kind", toJson what), ("scope", toJson scope), ("name", toJson xs),
        ("line", toJson d.span.start.line), ("start", toJson d.span.start.offset),
        ("end", toJson d.span.stop.offset)]
    match d.val with
    | .moduleDef x body => rows := rows ++ (inventory t (scope ++ [x.val]) body).toArray
    | .backendModules _ _ names => for x in names do rows := rows.push (site "backendImport" [x])
    | .directive (.termRep _ _ p ..) => rows := rows.push (site "termRep" (components p))
    | .directive (.typeRep _ p ..) => rows := rows.push (site "typeRep" (components p))
    | .directive (.termination _ p _) => rows := rows.push (site "termination" (components p))
    | .directive (.patternMatch _ _ p ..) => rows := rows.push (site "patternMatch" (components p))
    | .types defs => for x in defs do
        if x.body matches .opaque then rows := rows.push (site "opaque" [x.name.val])
    | .spec x ascii _ =>
      unless (x.val :: ascii.toList).any bound.contains do
        rows := rows.push (site "valWithoutBody" [x.val])
    | .claim k _ x _ => rows := rows.push (site (kind k) [x.val])
    | _ => pure ()
  return rows.toList

private def typeText : Core.Ty 0 → String
  | .bool => "bool"
  | .nat => "nat"
  | .named c _ _ => String.intercalate "." (c.modulePath ++ [c.name])
  | .list t => "list " ++ typeText t
  | .arr a b => typeText a ++ " -> " ++ typeText b
  | _ => panic! "unexpected scalar scheme"

private def profile (t : Surface.Target) (f : Surface.File) : Json :=
  if f.filename == "library/bool.lem" then
    match Boolean.load t f with
    | .error e => failure "import" e
    | .ok b => Json.mkObj [("claims", toJson (values b.claims)),
        ("client", toJson (Library.Tests.client t f).toOption),
        ("obligations", toJson (b.obligations.map (·.span.start.line)))]
  else if f.filename == "manual/display42.lem" || f.filename == "manual/display44.lem" then
    let op := if f.filename == "manual/display42.lem" then Boolean.Op.neg else .bin .conj
    match Boolean.checkBlock (4 * f.source.utf8ByteSize + 1) t Boolean.empty [op] f.decls with
    | .error e => failure "equation" e
    | .ok b => Json.mkObj [("equation", toJson op.key),
        ("obligations", toJson (b.obligations.map (·.span.start.line)))]
  else Json.null

private def record (corpus : Corpus) (path : String) (r : Check Surface.File) : Json :=
  let paths := closure corpus path
  let target := fun t =>
    let result := link corpus t paths
    match r with
    | .error _ => result
    | .ok f => result.mergeObj (Json.mkObj [
        ("inventory", toJson (inventory t [(moduleName f).getD ""] f.decls)),
        ("import", profile t f)])
  Json.mkObj [("path", toJson path), ("closure", toJson paths),
    ("imports", toJson (r.toOption.map (fun f => f.imports.map components))),
    ("hol", target .hol), ("isabelle", target .isabelle)]

public def main (args : List String) : IO Unit := do
  let dir :: paths := args | throw (IO.userError "expected corpus directory and relative paths")
  let corpus ← paths.mapM fun (path : String) => do
    let text ← IO.FS.readFile (System.FilePath.mk dir / path)
    return (path, Surface.parseFileNamed path text)
  IO.println (toJson (Scalar.externals.map fun e => (e.key, typeText e.ty))).compress
  for (path, r) in corpus do IO.println (record corpus path r).compress
