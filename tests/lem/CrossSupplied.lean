module

import Silmaril.Logic.Lem.CrossTarget.Compound.Check
meta import Silmaril.Logic.Lem.CrossTarget.Compound.Check
import Silmaril.Logic.Lem.CrossTarget.Private.Thms
meta import Silmaril.Logic.Lem.CrossTarget.Private.Thms
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Recursive
meta import Silmaril.Logic.Lem.CrossTarget.Scheduled.Recursive
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Iteration
meta import Silmaril.Logic.Lem.CrossTarget.Scheduled.Iteration
import Silmaril.Logic.Lem.CrossTarget.Scheduled.Supplied.Thms
meta import Silmaril.Logic.Lem.CrossTarget.Scheduled.Supplied.Thms
import Silmaril.Logic.Lem.Library.Word.Configuration.Standard
import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Thms
meta import Silmaril.Logic.Lem.Library.Word.Agreement.Selected.Thms
import tests.lem.standard.Supplements
meta import tests.lem.standard.Supplements
import Lean.Data.Json

/-! Strict joint replay of the checkpoint's link-only interpretations. -/

open Silmaril.Logic.Lem CrossTarget Elaboration
open Lean (Json toJson)
open Tests.Supplements (extras setup guarded setup_prepared words_eq)

private def config (ss : Sources) (t : Surface.Target) (p : Standard.Prepared t) :=
  setup (extras t (ss.map Prod.fst)) guarded t p

private structure Run (ss : Sources) (fs : List Surface.File) (t : Surface.Target) where
  plan : Standard.Prepared t
  ready : Standard.prepare t fs (profile := Tests.Supplements.profile t (ss.map Prod.fst)) = .ok plan
  source : SourceDevelopmentWith (config ss t plan).rules (config ss t plan).prepared.types ss
  linked : linkSourcesWith (config ss t plan).rules (config ss t plan).prepared.types
    (config ss t plan).hooks ss = .ok source

private def Run.spine {ss fs t} (r : Run ss fs t) : Spine t ss :=
  let c := config ss t r.plan
  .ofCombined c.prepared c.incl c.hooks r.source

private theorem Run.types {ss fs t} (r : Run ss fs t) :
    r.spine.world.types = r.plan.types :=
  r.source.development.files.extension.types_eq.trans
    (congrArg Standard.Prepared.types (setup_prepared _ _ _ _))

private def link (ss : Sources) (fs : List Surface.File) (t : Surface.Target) : Check (Run ss fs t) :=
  match ready : Standard.prepare t fs (profile := Tests.Supplements.profile t (ss.map Prod.fst)) with
  | .error e => .error e
  | .ok p =>
    let c := config ss t p
    match ran : linkSourcesWith c.rules c.prepared.types c.hooks ss with
    | .error e => .error e
    | .ok d => .ok ⟨p, ready, d, ran⟩

private def commonTypes {ss fs} (a : Run ss fs .hol) (b : Run ss fs .isabelle) :
    Option (PLift (a.plan.types = b.plan.types ∧ HEq a.plan.results? b.plan.results?)) :=
  if empty : a.plan.layouts.isEmpty ∧ b.plan.layouts.isEmpty then
    have layouts := (List.isEmpty_iff.mp empty.1).trans (List.isEmpty_iff.mp empty.2).symm
    have eq := prepared_same a.ready b.ready layouts (words_eq (ss.map Prod.fst))
    some ⟨eq⟩
  else none

-- Locations refer to the original expression, as in the checkpoint.
private def claimSite {w} (o : Obligation w) : Json :=
  let kind := match o.kind with
    | .assertion => "assert" | .lemma => "lemma" | .theorem => "theorem"
  .mkObj [("key", toJson o.key), ("kind", toJson kind), ("file", toJson o.source.span.start.file),
    ("line", toJson o.source.span.start.line)]

private def summary {ss fs t} (keep : Key → Bool) (result : Check (Run ss fs t)) : Json :=
  match result with
  | .error e => .mkObj [("error", toJson (toString e))]
  | .ok r =>
    let d := r.spine
    let claims := d.development.obligations.filter fun o => keep o.key
    let labels : List Key := claims.map (·.key)
    let openLabels := claims.filterMap fun o => if o.concrete?.isNone then some o.key else none
    let unavailable := (d.development.exports.unavailable.map Prod.fst).eraseDups.filter keep
    let expected : List Key := (declarations fs).filterMap fun (path, decl) => do
      let .claim kind ts n _ := decl.val | none
      guard (selected t (claimTargets kind ts) && keep (path ++ [n.val]))
      return path ++ [n.val]
    let covered := decide (labels.Nodup ∧ expected.Nodup) &&
      labels.length == expected.length && expected.all labels.contains
    .mkObj [("coversLabels", toJson covered), ("supplies", toJson (extras t (ss.map Prod.fst))), ("jobs", toJson d.jobs.length),
      ("rootLabels", toJson labels), ("openLabels", toJson openLabels),
      ("claimSites", toJson (claims.map claimSite)), ("unavailable", toJson unavailable),
      ("factories", toJson d.finalInventory.context.factories.length)]

private def alternatives {ss} (h : Spine .hol ss) (i : Spine .isabelle ss) (keep : Key → Bool) : List Json :=
  (declarations h.source.inputs).filterMap fun (path, decl) => do
    let .value (.plain ts b) := decl.val | none
    guard (keep path && !selected .hol ts && !selected .isabelle ts)
    let (n, rhs) ← bindingRhs b
    let k := path ++ [n.val]
    let site := Json.mkObj [("key", toJson k), ("line", toJson decl.span.start.line)]
    if (h.otherPair? i k decl.span rhs).isSome then
      return site.mergeObj (.mkObj [("check", toJson "adjacent")])
    match Private.checkPair h i k decl.span rhs with
    | .error e => some (site.mergeObj (.mkObj [("error", toJson (toString e))]))
    | .ok a =>
      let left := a.val.1
      let right := a.val.2
      return site.mergeObj (.mkObj [("check", toJson "private"), ("valLine", toJson left.site.span.start.line),
        ("anchors", toJson [left.anchor.decl.span.start.line, right.anchor.decl.span.start.line]),
        ("needs", toJson (left.spec.qualified.needs.map fun n => (n.cls.path, n.param.val)))])

-- Record spellings and locations, since disjoint inlines can share a
-- name. Strict.excludedInline provides the paired evidence at each site.
private def excludedInlines (fs : List Surface.File) (keep : Key → Bool) : List (Key × Nat) :=
  (inventory fs).filterMap fun s =>
    if s.kind = .inline ∧ keep s.key ∧ !s.on .hol ∧ !s.on .isabelle then
      some (s.key, s.span.start.line)
    else none

-- Use written subject paths. Qualified directives may reference an
-- imported symbol, so the enclosing module is recorded separately.
private def skippedReps (fs : List Surface.File) (keep : Key → Bool) : List Json :=
  (declarations fs).filterMap fun (path, decl) => do
    let .directive (.termRep dst _ name _ rep) := decl.val | none
    guard (keep path && ![Surface.Target.hol, .isabelle].contains dst)
    let status := match rep with
      | .undefined => "undefined"
      | _ => if Directives.Inactive.Replacement.foreign rep then "foreign" else "typed"
    return .mkObj [("scope", toJson path), ("line", toJson decl.span.start.line),
      ("target", toJson (targetName dst)), ("subject", toJson (components name)), ("status", toJson status)]

-- One separate final-instance check on each side for every requested
-- definition. Keep the distinction between a declined replay and a
-- counterexample to preservation.
private def finalChecks {ss} (h : Spine .hol ss) (i : Spine .isabelle ss) : List Json :=
  let keys := [["Basic_classes", "pairGreater"], ["Basic_classes", "pairGreaterEq"], ["Maybe", "maybeEqual"]]
  let owners := h.source.inputs.filterMap moduleName
  (keys.filter (fun k => k.head?.any owners.contains)).map fun k =>
    match h.checkFinal i k with
    | .ok _ => Json.mkObj [("key", toJson k), ("checked", toJson true)]
    | .error e => Json.mkObj [("key", toJson k), ("error", toJson (toString e))]

-- Inspect original definition notes, including primitive installations
-- that need not have an ordinary body to retranslate.
private def classKeys {ss t} (d : Spine t ss) :=
  (d.classNotes.filterMap fun
    | .definition k _ => some k
    | _ => none).eraseDups

private def unionMap : Key := ["Set", "bigunionMap"]

private def references {s} (w : World) (b : Body w.frag s) : List Key :=
  Library.Word.Agreement.Selected.uses w b

private def preservation {ss t} (d : Spine t ss) (k : Key) : Json :=
  match d.replay k with
  | .error e => .mkObj [("error", toJson (toString e))]
  | .ok r =>
    let details := if k == unionMap then
      .mkObj [("stored", toJson ((d.world.bodyAt k).map (fun b => references d.world b.term))),
        ("final", toJson (references d.world r.out.2))]
      else Json.mkObj []
    match r.check with
    | .ok _ => details.mergeObj (.mkObj [("method", toJson "direct")])
    | .error e =>
      -- Keep the collection operations opaque. The changed SetType
      -- factories are identified by symbol before unfolding them.
      if k == unionMap && (Compound.expandedReplay? r 1 [["Set", "bigunion"], ["Set", "map"]]).isSome then
        details.mergeObj (.mkObj [("method", toJson "expanded")])
      else details.mergeObj (.mkObj [("error", toJson (toString e))])

private def classReplays {ss} (h : Spine .hol ss) (i : Spine .isabelle ss) (keep : Key → Bool) : List Json :=
  let hs := classKeys h
  let is := classKeys i
  ((hs ++ is).eraseDups.filter keep).map fun k =>
    .mkObj [("key", toJson k), ("hol", if hs.contains k then preservation h k else .null),
      ("isa", if is.contains k then preservation i k else .null)]

-- Each supplement preserves the recursion policy outside its own
-- source form. This discharges governance for the actual typed cuts.
private theorem Run.governs {ss fs t} (r : Run ss fs t) {ts b} (ne : Recursion.Source.name b ≠ "unfoldr") :
    Recursion.Source.Governed r.spine.policy (.value (.recursive ts [b])) := by
  have base := r.plan.governsRecursion ts [b]
  change Recursion.Source.Governed (setup _ _ _ _).rules _
  cases t <;> simp only [setup] <;> split <;> first
    | exact base
    | exact Scheduled.governs_unfoldr ne base rfl
    | split <;> first
      | exact base
      | exact Scheduled.governs_unfoldr ne base rfl
      | exact Scheduled.governs_collections _ base rfl
      | exact Scheduled.governs_unfoldr ne (Scheduled.governs_collections _ base rfl) rfl

private def Run.recursive? {ss fs t k} (r : Run ss fs t) (a : Scheduled.Origin r.spine k) :
    Option {b // a.Equations b} :=
  match h : a.site.decl.val with
  | .value (.recursive _ [b]) =>
    if ok : a.site.scope.key (Recursion.Source.name b) = k ∧ Recursion.Source.name b ≠ "unfoldr" then
      some ⟨b, a.recursive h ok.1 (r.governs ok.2)⟩
    else none
  | _ => none

private def scheduled {ss fs t k} (run : Run ss fs t) (a : Scheduled.Origin run.spine k) : Json := Id.run do
  let d := run.spine
  let err := fun e : String => Json.mkObj [("error", toJson e)]
  let label := Json.mkObj [("line", toJson a.site.decl.span.start.line),
    ("needs", toJson (a.q.needs.map fun p => (p.cls.path, p.param.val)))]
  if a.site.decl.val matches .spec .. then
    return label.mergeObj (.mkObj [("kind", toJson "val"), ("saved", toJson (a.site.after.bodyAt k).isSome)])
  if (run.recursive? a).isSome then
    let kind := if (a.site.after.bodyAt k).isSome then "fold" else "iteration"
    return label.mergeObj (.mkObj [("kind", toJson kind)])
  match a.check with
  | .error e => return label.mergeObj (err (toString e))
  | .ok o =>
    let shape := if TupleShape.clear a.q.plain.body then "clear" else
      if o.source.group.toOption.join.isSome then "grouped" else "missing"
    let label := label.mergeObj (.mkObj [("kind", toJson (if o.body.mixed then "mixed" else "class")),
      ("shape", toJson shape)])
    match o.update with
    | .error e => return label.mergeObj (err (toString e))
    | .ok r =>
      let direct := (o.compare? r).isSome
      if direct && k != unionMap then return label.mergeObj (.mkObj [("method", toJson "direct")])
      let before := references a.site.before o.body.term
      let after := references d.world r.term
      let factories := d.finalInventory.context.factories.map Prod.fst
      let keep := (before ++ after).filter fun y => !factories.contains y
      let label := label.mergeObj (.mkObj [("stored", toJson before), ("final", toJson after)])
      if direct then return label.mergeObj (.mkObj [("method", toJson "direct")])
      if (o.compare? r 1 keep).isSome then return label.mergeObj (.mkObj [("method", toJson "expanded")])
      return label.mergeObj (err "changed final selection or unchecked comparison")

attribute [local instance] CrossTarget.Private.profileEq

private def installations {ss fs} (h : Run ss fs .hol) (i : Run ss fs .isabelle) (keep : Key → Bool) : List Json :=
  (((classKeys h.spine ++ classKeys i.spine).eraseDups).filter keep).map fun k => Id.run do
    let key := Json.mkObj [("key", toJson k)]
    let some a := Scheduled.origin? h.spine k | return key
    let some b := Scheduled.origin? i.spine k | return key
    let grouping := match a.input?, b.input? with
      | some x, some y => toJson (x.grouping?.isSome && decide (x.grouping? = y.grouping?))
      | _, _ => Json.null
    return key.mergeObj (.mkObj [("hol", scheduled h a), ("isa", scheduled i b),
      ("sameGrouping", grouping),
      ("sameProfile", toJson (decide (a.q = b.q))),
      ("sameFactories", toJson (decide (a.site.prior.context.factories = b.site.prior.context.factories)))])

private theorem Run.collections {ss fs t} (r : Run ss fs t) :
    r.plan.collections? = some (Standard.fullCollections t) := by
  rw [(Standard.prepare_profile r.ready).1, Tests.Supplements.profile_eq]
  unfold Tests.Supplements.options
  split <;> rfl

private theorem Run.policy {ss fs t} (r : Run ss fs t) :
    Scheduled.SpecPolicy r.plan r.spine.policy := by
  change Scheduled.SpecPolicy r.plan (setup _ _ _ _).rules
  cases t <;> simp only [setup] <;> split <;> first
    | exact Scheduled.SpecPolicy.standard _
    | exact Scheduled.SpecPolicy.unfoldr (Scheduled.SpecPolicy.standard _) rfl
    | split <;> first
      | exact Scheduled.SpecPolicy.standard _
      | exact Scheduled.SpecPolicy.unfoldr (Scheduled.SpecPolicy.standard _) rfl
      | exact Scheduled.SpecPolicy.ordered _ _
      | exact Scheduled.SpecPolicy.unfoldr (Scheduled.SpecPolicy.ordered _ _) rfl

private theorem Run.initialTypes {ss fs t} (r : Run ss fs t) : r.spine.types = r.plan.types :=
  congrArg Standard.Prepared.types (setup_prepared _ _ _ _)

private theorem Run.hasRules {ss fs t} (r : Run ss fs t) : r.spine.world.rules.isSome := by
  rw [r.spine.development.files.extension.rules_eq]
  rfl

-- Equations in the two designated runtimes, distinct from source
-- replay on either side. No mathematical operation is executed.
private def agreement {ss fs} (a : Run ss fs .hol) (b : Run ss fs .isabelle) (keep : Key → Bool) :
    Option Json := do
  let ⟨eq⟩ ← commonTypes a b
  have types := a.types.trans (eq.1.trans b.types.symm)
  let h := a.spine
  let i := b.spine
  let collect := Scheduled.collection? h i a.plan b.plan a.policy b.policy
    a.collections b.collections eq.1 eq.2
  let keys := (classKeys h ++ classKeys i).eraseDups.filter keep
  let mut pairs := []
  let mut supplied := []
  let ports := [Library.Collections.Op.subset, .union]
  for o in Library.Collections.catalog do
    if keys.contains o.slot.key || ports.contains o then
      if let some pair := collect o then
        if ports.contains o then pairs := pair.val :: pairs
        if keys.contains o.slot.key then supplied := o.slot.key :: supplied
  have widths : a.plan.size = b.plan.size := by
    rw [Library.Word.Configuration.prepare_selection a.ready, Library.Word.Configuration.prepare_selection b.ready,
      words_eq (ss.map Prod.fst)]
  let size := Scheduled.size? h i a.plan b.plan a.policy b.policy a.initialTypes b.initialTypes eq.1 widths
  let sizes := Library.Word.sizeOps.filterMap fun o =>
    if keys.contains o.key && (size o).isSome then some o.key else none
  let mut recursive := []
  let jobs := [(Recursion.Iteration.Kind.bounded, ["Set", "leastFixedPoint"]),
               (.unbounded, ["Set_extra", "leastFixedPointUnbounded"])]
  for (kind, k) in jobs do
    if keys.contains k then
      let result := Scheduled.iteration? h.development.files.extension i.development.files.extension
        pairs types kind k .bool (Library.Collections.set (.param (0 : Fin 1))) 1
        (ports.map (·.slot.key))
      if result.isSome then recursive := k :: recursive
  let lists := [["List","allDistinct"],["List","isPrefixOf"]].filter keys.contains
  if !lists.isEmpty then
    let structural := Scheduled.structural? h i a.plan b.plan a.policy b.policy
    let basis : Library.Word.Agreement.Selected.Table h.world i.world :=
      ⟨[Library.Basic.Op.structural.key], (structural.map Subtype.val).toList ++
        Compound.intrinsic types a.hasRules b.hasRules⟩
    let loaded := basis.load types lists
    for k in lists do
      if (Compound.savedPair? loaded.pairs types k).isSome then recursive := k :: recursive
  return .mkObj [("collections", toJson supplied), ("sizes", toJson sizes), ("recursions", toJson recursive)]

private def inspect (ss : Sources) (whole : Bool) : Json := Id.run do
  let base := Json.mkObj [("sources", toJson (ss.map Prod.fst))]
  let .ok fs := parseSources ss | return base
  let some name := fs.head?.bind moduleName | return base
  let keep := fun (k : Key) => whole || k.head? == some name
  let left := link ss fs .hol
  let right := link ss fs .isabelle
  let row := base.mergeObj (.mkObj [("hol", summary keep left), ("isa", summary keep right)])
  let .ok a := left | return row
  let .ok b := right | return row
  let h := a.spine
  let i := b.spine
  if let .error e := Compound.checkBinders h.development.obligations i.development.obligations then
    return row.mergeObj (.mkObj [("comparisonError", toJson (toString e))])
  match h.checkStrict i true with
  | .error e => return row.mergeObj (.mkObj [("comparisonError", toJson (toString e))])
  | .ok _ =>
    let agreed := agreement a b keep
    return row.mergeObj (.mkObj [("strict", toJson true), ("sameBinders", toJson true),
      ("sameTypes", toJson agreed.isSome), ("agreement", toJson agreed),
      ("classReplays", toJson (classReplays h i keep)), ("scheduled", toJson (installations a b keep)),
      ("excludedInlines", toJson (excludedInlines fs keep)), ("skippedReps", toJson (skippedReps fs keep)),
      ("alternatives", toJson (alternatives h i keep)), ("finalChecks", toJson (finalChecks h i))])

public def main (args : List String) : IO Unit := do
  let whole := args.head? == some "--whole"
  let [dir, manifest] := (if whole then args.drop 1 else args) | throw (IO.userError "expected repository and closure manifest")
  let input ← IO.FS.readFile manifest
  let batches : List (List String) ← IO.ofExcept ((Json.parse input).bind Lean.fromJson?)
  for files in batches do
    let ss ← files.mapM fun (path : String) => do return (path, ← IO.FS.readFile (System.FilePath.mk dir / path))
    IO.println (inspect ss whole).compress
    (← IO.getStdout).flush
