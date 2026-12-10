module

import Lean.Data.Json
import all Silmaril.Logic.Lem.Standard.Carriers
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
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
private def sourceClosure (corpus : Corpus) (root : String) : List String := Id.run do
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

private def groupArrow {n} (ty : Core.Ty n) (text : String) : String :=
  if ty matches .arr .. then "(" ++ text ++ ")" else text

-- Render the closed scalar types and the rank-one comparison signatures
-- in the reference printer's notation. Preserve other nominal profiles verbatim.
private def typeText (params : List String) : Core.Ty params.length → String
  | .param i => "'" ++ params[i.val]
  | .bool => "bool"
  | .nat => "nat"
  | t@(.named c _ _) =>
    if c.arity == 0 && c.numArity == 0 then String.intercalate "." (c.modulePath ++ [c.name])
    else reprStr t
  | .list t =>
    let elem := typeText params t
    "list " ++ (if t matches .arr .. | .list .. then "(" ++ elem ++ ")" else elem)
  | .prod a b => "(" ++ groupArrow a (typeText params a) ++ " * " ++ groupArrow b (typeText params b) ++ ")"
  | .arr a b => groupArrow a (typeText params a) ++ " -> " ++ typeText params b

private def typeOnly (site : String × Option String × Signature) : Json :=
  let (name, ascii, sig) := site
  Json.mkObj [("name", toJson name), ("ascii", toJson ascii), ("params", toJson sig.params),
    ("type", toJson (typeText sig.params sig.result))]

-- An installation records what actually reached the linked world. The
-- target-specific inventory below lists candidates even on blocked files.
private def installation : Job → Option Json
  | .install s d p => some (Json.mkObj [
      ("file", toJson d.span.start.file), ("line", toJson d.span.start.line),
      ("foreign", toJson (Standard.foreignSite (.install s d p))),
      ("scope", toJson s.path), ("values", toJson p.values),
      ("types", toJson (p.types.map (·.name))), ("metadata", toJson p.metadata),
      ("subjects", toJson p.subjects), ("aliases", toJson p.aliases), ("pendingAliases", toJson p.pendingAliases),
      ("unavailable", toJson (p.unavailable.map typeOnly)), ("awaitUndefined", toJson p.awaitUndefined),
      ("confirmsUndefined", toJson p.confirmsUndefined), ("unavailableAliases", toJson p.unavailableAliases),
      ("constructors", toJson p.constructors), ("reservedTypes", toJson p.typeReservations),
      ("pending", toJson (p.pending.map Prod.fst)), ("families", toJson p.families),
      ("typeBindings", toJson (p.typeBindings.map Prod.fst)), ("pendingFamily", toJson (p.pendingFamily.map Prod.fst))])
  | _ => none

private def jobFile : Job → String
  | .install _ d _ => d.span.start.file
  | .definition _ _ _ e | .claim _ _ _ e => e.span.start.file

private def definition : Job → Option Key
  | .definition k .. => some k
  | _ => none

private def kind : Surface.ClaimKind → String
  | .assertion => "assert" | .theorem => "theorem" | .lemma => "lemma"

-- The runtime observes concrete claims only. Do not sample an open
-- theorem at the default point and count it as a Boolean assertion.
private def openClaim {w} (o : Obligation w) : Option Json :=
  match o.body with
  | .concrete _ => none
  | .schema ls ds .. =>
    let types := List.ofFn fun i => typeText ds.params (ds.ctx i)
    some <| Json.mkObj [("key", toJson o.key), ("kind", toJson (kind o.kind)),
      ("file", toJson o.source.span.start.file), ("line", toJson o.source.span.start.line),
      ("params", toJson ds.params), ("binders", toJson (ls.zip types))]

private def closedClaim {w} (c : Claim w) : Json :=
  Json.mkObj [("key", toJson c.key), ("kind", toJson (kind c.kind)),
    ("file", toJson c.source.span.start.file), ("line", toJson c.source.span.start.line)]

private def outcome {t reg w inputs} (root : String) (r : Check (Build t reg w inputs))
    (observe := true) : Json :=
  match r with
  | .error e => failure "link" e
  | .ok b => Json.mkObj [("phase", toJson "ok"), ("order", toJson (b.order.map (·.filename))),
      ("rootJobs", toJson (b.files.jobs.countP fun j => jobFile j == root)),
      ("definitions", toJson (b.files.jobs.filterMap definition)),
      ("separated", toJson b.separated), ("jobs", toJson b.files.jobs.length),
      if observe then ("claims", toJson (values b.claims))
        else ("closedClaims", toJson (b.claims.map closedClaim)),
      ("openClaims", toJson (b.obligations.filterMap openClaim)),
      ("installations", toJson (b.files.jobs.filterMap installation))]

-- No runtime evaluator is supplied for full quantification. If linking
-- ever forces this function, the interpreter fails. In particular the
-- logical report inspects claim keys and types without calling Claim.run.
open Classical in
@[extern "lem_audit_no_predicate_evaluator"]
private def universal {α : Type} (f : α → Bool) : Bool := decide (∀ x, f x = true)

private def quantifier (D : Core.TypeModel) : @Core.Model D ⟨Indreln.Compile.Quantifier⟩
  | _, .all, _ => universal

private abbrev Full := (D : Core.TypeModel) → Standard.Predicates D

private def predicates : Full :=
  fun D => ⟨quantifier D, by funext _ op; cases op; rfl⟩

-- Keep the real catalogue's names and schemes available to the interpreter.
-- Every value calls the corresponding entry of Standard.realOperations.
-- The proof in model compares the entire list, including the observations.
-- As with universal, there is deliberately no runtime evaluator.
namespace LogicalReals
open Core

private abbrev table (D : TypeModel) := Numbers.Rational.types (Standard.realBase D)
private def prover (isa : Bool) : Surface.Target := if isa then .isabelle else .hol

private theorem inside (D : TypeModel) (isa : Bool) (i : Fin 13) :
    i.val < (Standard.realOperations (prover isa) D).length := by cases isa <;> exact i.isLt

private noncomputable def field (D : TypeModel) (isa : Bool) (i : Fin 13) :=
  (Standard.realOperations (prover isa) D)[i.val]'(inside D isa i)

@[extern "lem_audit_no_real_evaluator"]
private def realApply (D : TypeModel) (isa : Bool) (i : Fin 13) (a b : Ty 0)
    (h : (field D isa i).ty = .arr a b) (x : @Val 0 (table D) Fin.elim0 a) :
    @Val 0 (table D) Fin.elim0 b :=
  (cast (congrArg (fun ty => @Val 0 (table D) Fin.elim0 ty) h) (field D isa i).value) x

private def wrap (D : TypeModel) (isa : Bool) (i : Fin 13) (name : String) (a b : Ty 0)
    (h : (field D isa i).ty = .arr a b := by cases ‹Bool› <;> rfl) :
    Numbers.Op (table D) :=
  ⟨"Num", "real" ++ name, .arr a b, realApply D isa i a b h⟩

private def operations (D : TypeModel) (isa : Bool) : List (Numbers.Op (table D)) :=
  let r := Numbers.Fields.ty
  let f := Ty.arr r r
  let p := Ty.arr r .bool
  [wrap D isa 0 "FromNumeral" Scalar.numeral r, wrap D isa 1 "FromInteger" Scalar.integer r,
   wrap D isa 2 "Div" r f, wrap D isa 3 "Sqrt" r r,
   wrap D isa 4 "Floor" r Scalar.integer, wrap D isa 5 "Ceiling" r Scalar.integer,
   wrap D isa 6 "Add" r f, wrap D isa 7 "Minus" r f, wrap D isa 8 "Mult" r f,
   wrap D isa 9 "Less" r p, wrap D isa 10 "LessEqual" r p,
   wrap D isa 11 "Greater" r p, wrap D isa 12 "GreaterEqual" r p]

private def model (t : Surface.Target) : Standard.RealModel t := fun D =>
  match t with
  | .hol => ⟨operations D false, rfl⟩
  | .isabelle => ⟨operations D true, rfl⟩
  | .ocaml | .coq | .tex | .html | .lem => ⟨[], rfl⟩

end LogicalReals

private def hasNum (fs : List Surface.File) := fs.any fun f => moduleName f == some "Num"

-- Report the failing stage without allocating carriers again on rejection.
private def staged (t : Surface.Target) (fs : List Surface.File) (q : Option Full)
    (rr : Option (Standard.RealModel t)) :
    String × Check (Σ p : Standard.Prepared t, DevelopmentWith p.rules p.types fs) :=
  let plan := Standard.prepare t fs q rr
  (if plan.isOk then "link" else "prepare", do
    let p ← plan
    return ⟨p, ← linkFilesWith p.rules p.types p.hooks fs⟩)

private theorem staged_eq (t : Surface.Target) (fs : List Surface.File) (q : Option Full)
    (rr : Option (Standard.RealModel t)) :
    (staged t fs q rr).2 = Standard.linkFiles t fs q rr := rfl

private theorem logical_eq (t : Surface.Target) (fs : List Surface.File) :
    (staged t fs (some predicates) (if hasNum fs then some (LogicalReals.model t) else none)).2 =
      Standard.linkFiles t fs (some Standard.fullPredicates)
        (if hasNum fs then some (Standard.fullReals t) else none) := by
  have eq : predicates = Standard.fullPredicates := funext fun D => (predicates D).eq_full
  rw [eq, Standard.RealModel.eq_full (LogicalReals.model t), staged_eq]

private def link (corpus : Corpus) (target : Surface.Target) (root : String) (paths : List String) : Json := Id.run do
  let blocked := fun phase err =>
    let diagnostic := failure phase err
    Json.mkObj [("plain", diagnostic), ("library", diagnostic), ("standard", diagnostic), ("logical", diagnostic)]
  let mut files := []
  for path in paths do
    match corpus.lookup path with
    | none => panic! "path missing from input corpus"
    | some (.error e) => return blocked "parse" e
    | some (.ok f) => files := f :: files
  files := files.reverse
  let report := fun q rr =>
    let (stage, result) := staged target files q rr
    match result with
    | .error e => failure stage e
    | .ok ⟨_, b⟩ => outcome root (.ok b) q.isNone
  let rr := if hasNum files then some (LogicalReals.model target) else none
  let logical := (report (some predicates) rr).mergeObj (Json.mkObj [("mathematicalReals", toJson rr.isSome)])
  let standard := Json.mkObj [("standard", report none none), ("logical", logical)]
  if let .error e := validateInputs files then
    return (blocked "inputs" e).mergeObj standard
  return standard.mergeObj <| Json.mkObj [
    ("plain", outcome root (linkFiles target files)),
    ("library", outcome root (linkFilesWith (Library.Adapter.rules target .unit)
      (Scalar.types .unit) (Library.Adapter.standard target .unit) files))]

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
    | .directive (.termRep _ _ p _ .undefined) => rows := rows.push (site "undefined" (components p))
    | .directive (.termRep _ _ p ..) => rows := rows.push (site "termRep" (components p))
    | .directive (.typeRep _ p ..) => rows := rows.push (site "typeRep" (components p))
    | .directive (.sorts _ p sorts) => rows := rows.push ((site "sorts" (components p)).mergeObj
        (Json.mkObj [("sorts", toJson sorts)]))
    | .directive (.compileMessage _ p msg) => rows := rows.push ((site "compileMessage" (components p)).mergeObj
        (Json.mkObj [("message", toJson msg)]))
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
  else if f.filename == "real_slice/num.lem" then
    toJson ((LogicalReals.model t .unit).val.map fun e => (e.key, typeText [] e.ty))
  else Json.null

private def record (corpus : Corpus) (path : String) (r : Check Surface.File) : Json :=
  let paths := sourceClosure corpus path
  let target := fun t =>
    let result := link corpus t path paths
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
  IO.println (toJson (Scalar.externals.map fun e => (e.key, typeText [] e.ty))).compress
  let tasks := corpus.toArray.map fun (path, r) =>
    Task.spawn fun _ => (record corpus path r).compress
  for task in tasks do IO.println task.get
