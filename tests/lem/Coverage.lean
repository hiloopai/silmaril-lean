module

import Lean.Data.Json
import tests.lem.positive.Imports
meta import tests.lem.positive.Imports
import tests.lem.positive.Reading
meta import tests.lem.positive.Reading
import Silmaril.Logic.Lem.Datatype.Source.Refutations.Defs
meta import Silmaril.Logic.Lem.Datatype.Source.Refutations.Defs
import Silmaril.Logic.Lem.Recursion.Examples.Out10.Checked
meta import Silmaril.Logic.Lem.Recursion.Examples.Out10.Checked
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
import tests.lem.standard.Report
meta import tests.lem.standard.Report
import tests.lem.standard.Supplements
meta import tests.lem.standard.Supplements
import Silmaril.Logic.Lem.Library.Tests
meta import Silmaril.Logic.Lem.Library.Tests

/-! Run the actual file linker over each root and its reachable dependencies. -/

open Silmaril.Logic.Lem Elaboration Library
open Lean (Json toJson)
open Silmaril.Logic.Lem.Tests.Report (failure kind outcome typeText values)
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

open Tests.Positive (Authority)
open Reconstruction.Whole (Bundle)

private def reportLink {t r} (p : Standard.Prepared t) (root : String) (ss : Sources)
    (inc : Component p.rules r p.types) (auth : Authority p r) (hooks : Hooks (some r) p.types)
    (extra : Option (Bundle (some r) p.types) := none)
    (allow : Pattern.Source.Completion.Permit p.patterns r := fun _ => none)
    (miss : Option (Pattern.Source.Completion.Point p r) := none) : Json :=
  match linkSourcesWith r p.types hooks ss with
  | .error e => failure "link" e
  | .ok b =>
    let result := outcome root (.ok b.development) false
    if !(root.startsWith "tests/") then result else
    let B := Tests.Positive.bundle p inc auth hooks extra
    let R := Pattern.Source.Completion.Scoped.reader p inc root B.install hooks allow miss
    let data := result.mergeObj (Tests.Positive.report root R b.development)
    if root == "tests/backends/pats3.lem" then
      data.mergeObj (.mkObj [("offsetSamples", toJson (offsetSamples p b.development))])
    else if root != "tests/ident_backend/basic_exprs.lem" then data else
    -- The unused existential binder does not occur in the result type.
    -- Read the arity of the saved Boolean body without evaluating it.
    let arity := (b.development.world.bodyAt ["Basic_exprs", "test58"]).bind fun v =>
      if v.scheme.body matches .bool then some v.scheme.arity else none
    data.mergeObj (.mkObj [("test58BoolArity", toJson arity)])

private def completedLink {t r} (policy : Completion) (root : String) (ss : Sources)
    (p : Standard.Prepared t) (inc : Component p.rules r p.types)
    (auth : Authority p r) (base : Elaboration.Adapter r p.types) (lib : Tests.Positive.Imports p r) : Json :=
  match policy with
  | .doBlock =>
    letI := p.types
    let m := Sugar.Standard.completion p Silmaril.Logic.HOL.Pointed.point
    let b := Pattern.Source.Completion.pointBasis p
    let host := base _ (Sugar.Standard.original b r)
    let opt := Sugar.Standard.completeDo p b ((Basis.onSelf m).hom _ .fresh)
      (Sugar.Standard.extendComponent b inc) host
    let part := Sugar.Standard.original (D := p.types) b r
    reportLink p root ss (inc.trans part) ⟨auth.back, auth.desc⟩
      (atRoot root host opt) (some (lib.lift part lib.pick).bundle) (miss := some (Pattern.Source.Completion.rightPoint p r))
  | .rows =>
    let matchPart := Pattern.Partial.component p.patterns r p.types
    let params := Pattern.Partial.Parameter.component p.patterns _ p.types
    let opt := p.parameterOver (inc.trans matchPart) (p.pointOver inc base)
    let combined := matchPart.trans params
    let functions := Pattern.Partial.Function.component p.patterns _ p.types
    let allRows := p.functionOver (inc.trans combined) opt
    let grant := Pattern.Source.Completion.rows (params.trans functions).rules functions.rules
      (Component.refl (D := p.types) _).rules
    let std := inc.trans (combined.trans functions)
    let hooks := atRoot root (base _ (combined.trans functions)) allRows.hooks
    let recs := Recursion.Clauses.Written.bundle p std hooks (Pattern.Source.Completion.parameter functions.rules)
    let imported := (lib.lift (combined.trans functions) lib.pick).bundle
    reportLink p root ss std ⟨auth.back, auth.desc⟩ hooks
      (some (imported.union (Tests.Positive.inFile root recs))) (allow := grant)
  | .parameter =>
    let part := Pattern.Partial.Parameter.component p.patterns r p.types
    reportLink p root ss (inc.trans part) ⟨auth.back, auth.desc⟩
      (atRoot root (base _ part) (p.parameterOver inc base).hooks) (some (lib.lift part lib.pick).bundle)
      (allow := Pattern.Source.Completion.parameter (Component.refl (D := p.types) _).rules)

private def tryPolicy {t r} (policy : Option Completion) (root : String) (ss : Sources)
    (p : Standard.Prepared t) (inc : Component p.rules r p.types) (auth : Authority p r)
    (base : Elaboration.Adapter r p.types) (lib : Tests.Positive.Imports p r)
    (extra : Option (Bundle (some r) p.types) := none) :=
  match policy with
  | some mode => completedLink mode root ss p inc auth base lib
  | none =>
    let imports := lib.bundle
    let readers := match extra with
      | some jobs => imports.union jobs
      | none => imports
    reportLink p root ss inc auth base.hooks (some readers)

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
      let lib := (Tests.Positive.supply add u t p.val).extra
      let B := Tests.Positive.bundle _ cfg.incl (Tests.Positive.policy add u t p.val) h (some lib)
      let data := (outcome root (.ok d) false).mergeObj (Tests.Positive.report root (B.readerWith _ cfg.incl 256 h) d)
      data.mergeObj (.mkObj [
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
    let auth := Tests.Positive.policy add u t p
    let lib := Tests.Positive.Imports.ofSupply (Tests.Positive.supply add u t p)
    let prior := (Tests.Supplements.composable add u t p).adapter
    if add.contains "recursiveClauses" then
      let r := Recursion.Clauses.extend cfg.prepared cfg.incl prior
      let rest := Component.right (a := Recursion.Clauses.rules t) cfg.incl.rules.1
      let pick := (Tests.Positive.Imports.clauses t).union lib.pick cfg.incl.rules.1
      tryPolicy policy root ss cfg.prepared (cfg.incl.trans rest)
        (auth.extend (Tests.Positive.clauses cfg.incl.rules.1)) (rootAdapter root rest prior r) (lib.lift rest pick)
    else if add.contains "binaryFold" then
      let b := Recursion.Nominal.Binary.extend cfg.prepared cfg.incl prior
      let rest := Component.right (a := Recursion.Nominal.Binary.rules cfg.prepared.groups t) cfg.incl.rules.1
      let std := cfg.incl.trans rest
      let bin := Component.left (a := Recursion.Nominal.Binary.rules cfg.prepared.groups t) cfg.incl.rules.1
      let fold := Recursion.Nominal.Binary.Written.bundle bin (cfg.prepared.classes.trans std)
      let pick := (Tests.Positive.Imports.binary cfg.prepared.groups t).union lib.pick cfg.incl.rules.1
      tryPolicy policy root ss cfg.prepared std (auth.extend (Tests.Positive.binary cfg.incl.rules.1 _))
        (rootAdapter root rest prior b) (lib.lift rest pick) (some (Tests.Positive.inFile root fold))
    else
      let relations := Indreln.Source.Coverage.Inputs.reader (Tests.Supplements.ownsRelations add u t p)
      tryPolicy policy root ss cfg.prepared cfg.incl auth prior lib (some (Bundle.ofReader relations cfg.prepared.types))

private def supplied (policy : Option Completion) (t : Surface.Target) (root : String) (fs : List Surface.File) :=
  extraLink policy t root fs (Silmaril.Logic.Lem.Tests.Standard.mathematical t)
    Silmaril.Logic.Lem.Tests.Words.release guarded

private theorem supplied_eq (policy : Option Completion) (t : Surface.Target) (root : String) (fs : List Surface.File) :
    supplied policy t root fs = extraLink policy t root fs (Standard.mathematical t)
      Word.Configuration.release ⟨Unfoldr.table outside, rfl⟩ := by
  unfold supplied
  rw [Silmaril.Logic.Lem.Tests.Standard.mathematical_eq, Silmaril.Logic.Lem.Tests.Words.release_eq]
  rfl

-- The relation and witnesses link, but the pure mode has no total
-- implementation. Preserve the ordinary outcomes and count neither a
-- strict success nor a pattern completion for this development.
open Recursion.Examples in
private def out10 (t : Surface.Target) (root : String) (fs : List Surface.File) : Json :=
  match Standard.prepare t fs (profile := Tests.Standard.mathematical t) with
  | .error e => failure "prepare" e
  | .ok p =>
    match Out10.linkRefuted p fs with
    | .error e => failure "link" e
    | .ok r =>
      let b := r.development
      let k := Out10.key "eval"
      let missing := b.world.vacant k && ((publicNames b.exports).resolve default k).toOption.isNone
      let data := (outcome root (.ok b) false).mergeObj (Tests.Positive.report root (Tests.Positive.partialReader p) b)
      data.mergeObj (.mkObj [
        ("phase", .str "refuted"), ("kind", .str "totalSelector"), ("key", toJson k),
        ("absent", toJson missing), ("rules", toJson (r.site.clauses.map (·.name.val)))])

-- Inspect the original final declaration independently of an earlier
-- failure. Its relevant fields use only bool and the group's own heads.
open Datatype.Source.BackendTests in
private def datatypeRefutation? (t : Surface.Target) (f : Surface.File) : Option Json := do
  let owner ← moduleName f
  let d ← f.decls.getLast?
  guard (active t d.val)
  let .types ds := d.val | none
  let label ← match ds with
    | [c] => (arrow? [owner] .initial c).map fun _ => "fullArrow"
    | [x, y] => (mutual? [owner] .initial x y).map fun _ => "emptyMutual"
    | _ => none
  let ctors := ds.flatMap fun x => match x.body with
    | .variant cs => Datatype.Source.names cs
    | _ => []
  return .mkObj [("phase", .str "refuted"), ("kind", .str label), ("line", toJson d.span.start.line),
    ("types", toJson (ds.map (·.name.val))), ("constructors", toJson ctors)]

private def refutation? (t : Surface.Target) (root : String) (fs : List Surface.File) : Option Json :=
  match root with
  | "tests/backends/textests/out10.lem" => some (out10 t root fs)
  | "tests/backends/coq_backend_skips.lem" | "tests/backends/coq_test.lem" =>
    fs.head?.bind (datatypeRefutation? t)
  | _ => none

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
      else if root.startsWith "tests/" then
        let bundle := Reconstruction.Whole.Bundle.standard d.prepared
        let reader := Numeric.Source.Whole.Clients.reader d.prepared bundle.install
        (name, data.mergeObj (Tests.Positive.report root reader d.development))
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
    let trials := withTrials data (fun c => supplied c target root files)
    if retry then
      if let some result := refutation? target root files then
        return trials.mergeObj (.mkObj [("refutation", result)])
    return trials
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
