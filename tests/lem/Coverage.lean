module

import Lean.Data.Json
import Silmaril.Logic.Lem.Standard.Opaque.BasicTypedefs
meta import Silmaril.Logic.Lem.Standard.Opaque.BasicTypedefs
import Silmaril.Logic.Lem.Recursion.Clauses.Adapter
meta import Silmaril.Logic.Lem.Recursion.Clauses.Adapter
import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Adapter
meta import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Adapter
import Silmaril.Logic.Lem.Pattern.Partial.Standard
meta import Silmaril.Logic.Lem.Pattern.Partial.Standard
import Silmaril.Logic.Lem.Sugar.Standard.Defs
meta import Silmaril.Logic.Lem.Sugar.Standard.Defs
import Silmaril.Logic.Lem.Shallow.Manual.OpaqueMap.Defs
meta import Silmaril.Logic.Lem.Shallow.Manual.OpaqueMap.Defs
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical
import Silmaril.Logic.Lem.Standard.TheSpec.Thms
meta import Silmaril.Logic.Lem.Standard.TheSpec.Thms
import tests.lem.standard.Supplements
meta import tests.lem.standard.Supplements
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

-- These test supplies carry the certified mathematical values but have
-- no external evaluators. The logical link must not call Claim.run.
open Silmaril.Logic.Lem.Tests.Numbers (predicates predicates_eq reals reals_eq)

private abbrev Full := (D : Core.TypeModel) → Standard.Predicates D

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
    (staged t fs (some predicates) (if hasNum fs then some (reals t) else none)).2 =
      Standard.linkFiles t fs (some Standard.fullPredicates)
        (if hasNum fs then some (Standard.fullReals t) else none) := by
  rw [predicates_eq, reals_eq, staged_eq]

-- Use the named-source entry point for the checkpoint. The successful
-- development retains a certificate of the parse of this entire batch.
private def mathematicalSources (t : Surface.Target) (ss : Sources) :=
  Standard.linkSources t ss (profile := Silmaril.Logic.Lem.Tests.Standard.mathematical t)

private theorem mathematicalSources_eq (t : Surface.Target) (ss : Sources) :
    mathematicalSources t ss = Standard.linkSources t ss (profile := Standard.mathematical t) := by
  unfold mathematicalSources
  rw [Silmaril.Logic.Lem.Tests.Standard.mathematical_eq]

-- These opt-in interpretations do not discharge any printer obligation.
-- The extern is link-only. The list equation is guarded by a finite trace.
open Library.Lists
open Tests.Supplements (outside guarded options setup)

private def extras (t : Surface.Target) (paths : List String) : List String :=
  if paths == ["manual/display43.lem"] then ["Display43.map"]
  else Tests.Supplements.extras t paths ++
    match paths.head? with
    | some "tests/backends/classes2.lem" => ["binaryFold"]
    | some "tests/ident_backend/basic_typedefs.lem" => ["Basic_typedefs.t22", "Basic_typedefs.t23", "Basic_typedefs.t24"]
    | some "tests/backends/pats3.lem" => ["recursiveClauses"]
    | _ => []

-- The client supplies a distinct qualified head. The printer text in
-- the report comes from the linked job, never the operator's meaning.
private def opaqueMapLink (t : Surface.Target) (root : String) (ss : Sources) : Json :=
  match Shallow.Manual.OpaqueMap.link t ss with
  | .error e => failure "link" e
  | .ok d =>
    let b := d.source.development
    let tokens := b.files.jobs.filterMap fun
      | .install _ ⟨_, .directive (.typeRep _ _ [] ⟨_, .backend name []⟩)⟩ _ => some name
      | _ => none
    (outcome root (.ok b) false).mergeObj (.mkObj [("typePrinters", toJson tokens)])

-- Keep the library dispatch when trying a declaration adapter in
-- the root. In particular, do not reroute an imported recursive group.
private def declarationsAt {r D} (root : String) (base opt : Hooks (some r) D) : Hooks (some r) D :=
  let route (d : Surface.Decl) := if d.span.start.file == root then opt else base
  { base with
    plan t s d := (route d).plan t s d
    install w hr hd s d := (route d).install w hr hd s d
    installStep w hr hd s d := (route d).installStep w hr hd s d
    installKeys w hr hd s d := (route d).installKeys w hr hd s d }

-- Completion is confined to expressions of the named test. Imported
-- definitions and all declaration hooks retain the exact prior policy.
private def atRoot {r D} (root : String) (base opt : Hooks (some r) D) : Hooks (some r) D :=
  { base with
    expression w hr hd ns ps go ls Γ e hint :=
      (if e.span.start.file == root then opt else base).expression w hr hd ns ps go ls Γ e hint
    expressionGroup w hr hd ns ps go ls Γ δ e hint group :=
      (if e.span.start.file == root then opt else base).expressionGroup w hr hd ns ps go ls Γ δ e hint group }

private inductive Completion
  | doBlock | parameter | rows

private def Completion.names : Completion → List String
  | .doBlock => ["doPoint"]
  | .parameter => ["parameterPoint"]
  | .rows => ["matchPoint", "parameterPoint", "functionPoint"]

private def completion? : String → Option Completion
  | "tests/ident_backend/do_notation.lem" => some .doBlock
  | "tests/backends/exps.lem" => some .parameter
  | "tests/backends/pats3.lem" | "tests/ident_backend/basic_exprs.lem" => some .rows
  | _ => none

-- Only evaluate the two scalar functions. All linked claims remain unevaluated.
open Core in
private def offsetSamples {t r fs} (p : Standard.Prepared t) (d : DevelopmentWith r p.types fs) :
    Option (List (Nat × String × String)) := do
  let rt := d.world.runtimeAt (d.files.extension.types_eq.trans p.scalars.eq_types.symm)
  let read (name : String) (a : Ty 0) : Option (@Val 0 (Scalar.types p.types) Fin.elim0 (.arr a Scalar.string)) := do
    let k := ["Pats3", name]
    let s : Scheme := ⟨0, .arr a Scalar.string⟩
    let v ← Shallow.value? d k s
    guard (v.key == k && decide ((d.world.bodyAt k).map (·.scheme) = some s))
    return rt s v.symbol Fin.elim0
  let f : Nat → List UInt8 ← read "test61" .nat
  let g : Nat → List UInt8 ← read "test61a" Scalar.natural
  ([0, 3, 4, 5, 28, 29, 30, 31, 39, 40, 41, 49, 50, 51] : List Nat).mapM fun x => do
    let left ← String.fromUTF8? ⟨(f x).toArray⟩
    let right ← String.fromUTF8? ⟨(g x).toArray⟩
    return (x, left, right)

private def reportLink {t r} (p : Standard.Prepared t) (root : String) (ss : Sources)
    (hooks : Hooks (some r) p.types) : Json :=
  match linkSourcesWith r p.types hooks ss with
  | .error e => failure "link" e
  | .ok b =>
    let data := outcome root (.ok b.development) false
    if root == "tests/backends/pats3.lem" then
      data.mergeObj (.mkObj [("offsetSamples", toJson (offsetSamples p b.development))])
    else if root != "tests/ident_backend/basic_exprs.lem" then data else
    -- The unused existential binder does not occur in the result type.
    -- Read the arity of the saved Boolean body without evaluating it.
    let arity := (b.development.world.bodyAt ["Basic_exprs", "test58"]).bind fun v =>
      if v.scheme.body matches .bool then some v.scheme.arity else none
    data.mergeObj (.mkObj [("test58BoolArity", toJson arity)])

private def completedLink {t r} (policy : Completion) (root : String) (ss : Sources)
    (p : Standard.Prepared t) (inc : Component p.rules r p.types) (base : Elaboration.Adapter r p.types) : Json :=
  match policy with
  | .doBlock =>
    letI := p.types
    let m := Sugar.Standard.completion p Silmaril.Logic.HOL.Pointed.point
    let b := Basis.on m
    let host := base _ (Sugar.Standard.original b r)
    let opt := Sugar.Standard.completeDo p b ((Basis.onSelf m).hom _ .fresh)
      (Sugar.Standard.extendComponent b inc) host
    reportLink p root ss (atRoot root host opt)
  | .rows =>
    let matchPart := Pattern.Partial.component p.patterns r p.types
    let params := Pattern.Partial.Parameter.component p.patterns _ p.types
    let opt := p.parameterOver (inc.trans matchPart) (p.pointOver inc base)
    let combined := matchPart.trans params
    let functions := Pattern.Partial.Function.component p.patterns _ p.types
    let allRows := p.functionOver (inc.trans combined) opt
    reportLink p root ss (atRoot root (base _ (combined.trans functions)) allRows.hooks)
  | .parameter =>
    let part := Pattern.Partial.Parameter.component p.patterns r p.types
    reportLink p root ss (atRoot root (base _ part) (p.parameterOver inc base).hooks)

private def tryPolicy {t r} (policy : Option Completion) (root : String) (ss : Sources)
    (p : Standard.Prepared t) (inc : Component p.rules r p.types) (base : Elaboration.Adapter r p.types) :=
  match policy with
  | some mode => completedLink mode root ss p inc base
  | none => reportLink p root ss base.hooks

private def rootAdapter {a b D} (root : String) (rest : Component a b D)
    (base : Elaboration.Adapter a D) (opt : Elaboration.Adapter b D) : Elaboration.Adapter b D :=
  fun _ i => declarationsAt root (base _ (rest.trans i)) (opt _ i)

-- Check the exports in a *later* client. These two jobs never count
-- toward the intact root and no imported claim is evaluated.
open Standard.Opaque BasicTypedefs in
private def typedefClient {t r fs more} (p : Standard.Prepared t)
    (ok : Protected p fs exampleTypes) (base : Hooks (some r) p.types)
    (d : DevelopmentWith r p.types more) : Json :=
  let text := "open import Basic_typedefs
    val trip : t24 * t24 -> t24 * t24
    let trip p = match C17 p with C17 q -> q end
    val width : t32 2 -> t32 2
    let width x = x"
  match parseSources [("use.lem", text)] with
  | .error e => failure "parse" e
  | .ok files =>
    match linkAfter base d files with
    | .error e => failure "link" e
    | .ok b =>
      let pair := (Shallow.value? b ["Use", "trip"] trip).map fun v =>
        (show Nat × Nat from readPair ok (v.apply Fin.elim0) (7, 11))
      let atom : Core.Ty 0 := .named (head "t29") Datatype.Adapter.anchor (fun _ => .bool)
      let ty := Numeric.Vector.vec (Numeric.Vector.vec (Numeric.Vector.vec atom 34) 32) 64
      let shape := (Shallow.value? b ["Use", "width"] ⟨0, .arr ty ty⟩).isSome
      Json.mkObj [("trip", toJson pair), ("width", toJson shape), ("separated", toJson b.separated)]

private def typedefs (t : Surface.Target) (fs : List Surface.File) (root : String) (ss : Sources)
    (add : List String) (u : Unfoldr.Supply outside) (profile : Standard.Profile t) : Json :=
  let cs := Standard.Opaque.BasicTypedefs.exampleTypes
  match Standard.Opaque.prepare t fs cs profile with
  | .error e => failure "prepare" e
  | .ok p =>
    let cfg := setup add u t p.val
    have ok : Standard.Opaque.Protected cfg.prepared fs cs :=
      (Tests.Supplements.setup_prepared add u t p.val).symm ▸ p.property
    let h := Standard.Opaque.hooks cfg.prepared cs ok cfg.hooks
    match linkSourcesWith _ _ h ss with
    | .error e => failure "link" e
    | .ok b =>
      let d := b.development
      (outcome root (.ok d) false).mergeObj (.mkObj [
        ("opaqueHeads", toJson (Standard.Opaque.published cs d.exports)),
        ("typedefClient", typedefClient _ ok h d)])

private def extraLink (policy : Option Completion) (t : Surface.Target) (root : String) (fs : List Surface.File)
    (base : Standard.Profile t) (words : Word.Configuration) (u : Unfoldr.Supply outside) : Json :=
  let ss := fs.map fun f => (f.filename, f.source)
  let add := extras t (fs.map (·.filename))
  if add.contains "Display43.map" then opaqueMapLink t root ss else
  let profile := options add base words
  if root == "tests/ident_backend/basic_typedefs.lem" then typedefs t fs root ss add u profile else
  match Standard.prepare t fs (profile := profile) with
  | .error e => failure "prepare" e
  | .ok p =>
    let cfg := setup add u t p
    let prior := (Tests.Supplements.composable add u t p).adapter
    if add.contains "recursiveClauses" then
      let r := Recursion.Clauses.extend cfg.prepared cfg.incl prior
      let rest := Component.right (a := Recursion.Clauses.rules t) cfg.incl.rules.1
      tryPolicy policy root ss cfg.prepared (cfg.incl.trans rest) (rootAdapter root rest prior r)
    else if add.contains "binaryFold" then
      let b := Recursion.Nominal.Binary.extend cfg.prepared cfg.incl prior
      let rest := Component.right (a := Recursion.Nominal.Binary.rules cfg.prepared.groups t) cfg.incl.rules.1
      tryPolicy policy root ss cfg.prepared (cfg.incl.trans rest) (rootAdapter root rest prior b)
    else tryPolicy policy root ss cfg.prepared cfg.incl prior

private def supplied (policy : Option Completion) (t : Surface.Target) (root : String) (fs : List Surface.File) :=
  extraLink policy t root fs (Silmaril.Logic.Lem.Tests.Standard.mathematical t)
    Silmaril.Logic.Lem.Tests.Words.release guarded

private theorem supplied_eq (policy : Option Completion) (t : Surface.Target) (root : String) (fs : List Surface.File) :
    supplied policy t root fs = extraLink policy t root fs (Standard.mathematical t)
      Word.Configuration.release ⟨Unfoldr.table outside, rfl⟩ := by
  unfold supplied
  rw [Silmaril.Logic.Lem.Tests.Standard.mathematical_eq, Silmaril.Logic.Lem.Tests.Words.release_eq]
  rfl

private def checkpointLink (t : Surface.Target) (root : String) (fs : List Surface.File) : Json :=
  let ss := fs.map fun f => (f.filename, f.source)
  let report := fun (name : String) (r : Check (Standard.Linked t ss)) (p : Standard.Profile t) =>
    match r with
    | .error e => (name, failure (if (Standard.prepare t fs (profile := p)).isOk then "link" else "prepare") e)
    | .ok d =>
      let data := outcome root (.ok d.development) false
      -- Validate the actual sentence without evaluating its quantifiers.
      if root == "library/function_extra.lem" then
        (name, data.mergeObj (.mkObj [("theSpecValidated", toJson (Standard.TheSpec.validate? d).isSome)]))
      else (name, data)
  Json.mkObj [report "standard" (Standard.linkSources t ss) {},
    report "mathematical" (mathematicalSources t ss) (Silmaril.Logic.Lem.Tests.Standard.mathematical t)]

private def link (corpus : Corpus) (target : Surface.Target) (root : String) (paths : List String)
    (checkpoint retry : Bool) : Json := Id.run do
  let add := if retry then extras target paths else []
  let withTrials := fun (data : Json) (trial : Option Completion → Json) =>
    if add.isEmpty then data else
    let strict := data.mergeObj (.mkObj [("supplies", toJson add), ("supplied", trial none)])
    match completion? root with
    | none => strict
    | some mode => strict.mergeObj (.mkObj [("completion", toJson mode.names), ("completed", trial (some mode))])
  let blocked := fun phase err =>
    let diagnostic := failure phase err
    let modes := if checkpoint then ["standard", "mathematical"] else ["plain", "library", "standard", "logical"]
    let data := Json.mkObj (modes.map fun m => (m, diagnostic))
    withTrials data (fun _ => diagnostic)
  let mut files := []
  for path in paths do
    match corpus.lookup path with
    | none => panic! "path missing from input corpus"
    | some (.error e) => return blocked "parse" e
    | some (.ok f) => files := f :: files
  files := files.reverse
  if checkpoint then
    let data := checkpointLink target root files
    return withTrials data (fun c => supplied c target root files)
  let report := fun q rr =>
    let (stage, result) := staged target files q rr
    match result with
    | .error e => failure stage e
    | .ok ⟨_, b⟩ => outcome root (.ok b) q.isNone
  let rr := if hasNum files then some (reals target) else none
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
    toJson ((reals t .unit).val.map fun e => (e.key, typeText [] e.ty))
  else Json.null

-- Top-level indices in the original parse, before target projection.
-- Ordinary module actions can change scope without publishing a job.
private def participation (t : Surface.Target) (f : Surface.File) : Json :=
  let selected := (f.decls.zipIdx).filter fun (d, _) => active t d.val
  Json.mkObj [("declarations", toJson f.decls.length), ("active", toJson (selected.map Prod.snd)),
    ("moduleActions", toJson (selected.countP fun (d, _) => d.val matches .modules ..))]

private def record (checkpoint retry : Bool) (corpus : Corpus) (path : String) (r : Check Surface.File) : Json :=
  let paths := sourceClosure corpus path
  let target := fun t =>
    let result := link corpus t path paths checkpoint retry
    match r with
    | .error _ => result
    | .ok f => result.mergeObj (Json.mkObj [
        ("inventory", toJson (inventory t [(moduleName f).getD ""] f.decls)),
        if checkpoint then ("participation", participation t f) else ("import", profile t f)])
  Json.mkObj [("path", toJson path), ("closure", toJson paths),
    ("imports", toJson (r.toOption.map (fun f => f.imports.map components))),
    ("hol", target .hol), ("isabelle", target .isabelle)]

public def main (args : List String) : IO Unit := do
  let retry := args.head? == some "--supplements"
  let checkpoint := retry || args.head? == some "--checkpoint"
  let dir :: paths := (if checkpoint then args.drop 1 else args) | throw (IO.userError "expected corpus directory and relative paths")
  let corpus ← paths.mapM fun (path : String) => do
    let text ← IO.FS.readFile (System.FilePath.mk dir / path)
    return (path, Surface.parseFileNamed path text)
  let catalog := Scalar.externals.map fun e => (e.key, typeText [] e.ty)
  if checkpoint then IO.println (toJson (Library.Adapter.libraryOwners, catalog)).compress
  else IO.println (toJson catalog).compress
  let tasks := corpus.toArray.map fun (path, r) =>
    Task.spawn fun _ => (record checkpoint retry corpus path r).compress
  for task in tasks do IO.println task.get
