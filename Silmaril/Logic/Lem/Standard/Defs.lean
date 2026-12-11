module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Logical.Thms
public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Null.Thms
public import Silmaril.Logic.Lem.Library.Structural.Maybe.Default
public import Silmaril.Logic.Lem.Library.Word.SizeLink
public import Silmaril.Logic.Lem.Recursion.Source.Hooks
public import Silmaril.Logic.Lem.Standard.Dispatch
public import Silmaril.Logic.Lem.Standard.LocalMatch.Qualified.Defs
import Silmaril.Proofs.Logic.Lem.Standard.Catalogues

/-! # The standard Lem source linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard
open Core Elaboration

variable {t : Surface.Target}

def Prepared.realizer (p : Prepared t) : Indreln.Source.Adapter.Realizer p.types :=
  fun b => p.results?.bind fun results => p.layouts.carriersOver p.witnesses results b

def Prepared.coreRules (p : Prepared t) :=
  (Library.Adapter.rules t p.types).union ((Library.Lists.rules t).union (Recursion.Source.policy t) rfl) rfl

def Prepared.termRules (p : Prepared t) :=
  p.syntaxRules.union (Classes.Adapter.rules t) rfl

/-- Keep the ordinary numeral hook's association of primitive inclusions. -/
def Prepared.scalarPart (p : Prepared t) {r} (i : Component (p.coreRules.union p.termRules rfl) r p.types) :
    Component (Library.Adapter.rules t p.types) r p.types :=
  (Component.left (a := Library.Adapter.rules t p.types)
    (b := (Library.Lists.rules t).union (Recursion.Source.policy t) rfl) rfl).trans
    ((Component.left (a := p.coreRules) (b := p.termRules) rfl).trans i)

def Prepared.classPart (p : Prepared t) :
    Component (Classes.Adapter.rules t) (p.coreRules.union p.termRules rfl) p.types :=
  (Component.right (a := p.syntaxRules) (b := Classes.Adapter.rules t) rfl).trans
    (Component.right (a := p.coreRules) (b := p.termRules) rfl)

/-- A recognized form commits, including on an error. Library checks
precede general jobs. Patterns and collections share constructor views. -/
def Prepared.sourceRules (p : Prepared t) : Rules :=
  let tokens := (Directives.Linker.BooleanTokens.rules t).union (Directives.Linker.Examples.combinators t) rfl
  let sites := (Directives.Linker.OrderingTokens.rules t).union (Directives.Linker.Field.rules p.groups t) rfl
  let directives := sites.union tokens rfl
  let declarations := (Indreln.Source.Adapter.policy t).union directives rfl
  (p.coreRules.union p.termRules rfl).union declarations rfl

def Prepared.rules (p : Prepared t) :=
  p.importRules.union p.sourceRules rfl

/-- All additional direct expression rules require a free canonical
global. These facts isolate clients from changes to the catalogues. -/
theorem Prepared.importReference (p : Prepared t) {w ns ps ls Γ e a u}
    (h : p.importRules.expression w ns ps ls Γ e a u) :
    ∃ path k, e = .ident path ∧ ls.finIdxOf? path.root.val = none ∧ ns.Resolves (components path) k :=
  Proofs.importReference p h

theorem Prepared.importBinding (p : Prepared t) {w s l ts b pub v}
    (h : p.importRules.declaration w s ⟨l, .value (.plain ts b)⟩ pub v) :
    (bindingRhs b).isSome :=
  Proofs.importBinding p h

theorem Prepared.noImportStep (p : Prepared t) {w ns ps ls Γ e a u cs} :
    ¬p.importRules.step w ns ps ls Γ e a u cs := by
  rintro ((h | h) | h) <;> contradiction

theorem Prepared.noImportDeclStep (p : Prepared t) {w s d pub v cs} :
    ¬p.importRules.declarationStep w s d pub v cs := by
  rintro ((h | h) | h) <;> contradiction

def Prepared.sourcePart (p : Prepared t) : Component p.sourceRules p.rules p.types :=
  by unfold Prepared.rules; apply Component.right

def Prepared.importPart (p : Prepared t) : Component p.importRules p.rules p.types :=
  by unfold Prepared.rules; apply Component.left

def Prepared.qualifiedPart (p : Prepared t) :
    Component (Numeric.Adapter.Constrained.rules t p.types) p.rules p.types :=
  (Component.right (a := p.numberRules.union p.externalRules rfl)
    (b := Numeric.Adapter.Constrained.rules t p.types) rfl).trans p.importPart

def Prepared.externalPart (p : Prepared t) : Component (p.numberRules.union p.externalRules rfl) p.rules p.types :=
  (Component.left (a := p.numberRules.union p.externalRules rfl)
    (b := Numeric.Adapter.Constrained.rules t p.types) rfl).trans p.importPart

def Prepared.expressionPart (p : Prepared t) : Component (p.coreRules.union p.termRules rfl) p.rules p.types :=
  let part : Component (p.coreRules.union p.termRules rfl) p.sourceRules p.types :=
    by unfold Prepared.sourceRules; apply Component.left
  part.trans p.sourcePart

def Prepared.classes (p : Prepared t) := p.classPart.trans p.expressionPart

def Prepared.syntaxPart (p : Prepared t) {r} (i : Component (p.coreRules.union p.termRules rfl) r p.types) :
    Component p.syntaxRules r p.types :=
  (Component.left (a := p.syntaxRules) (b := Classes.Adapter.rules t) rfl).trans
    ((Component.right (a := p.coreRules) (b := p.termRules) rfl).trans i)

def Prepared.numericPart (p : Prepared t) : Component (Numeric.Adapter.rules t p.types) p.rules p.types :=
  let h₁ : (p.groups.rules t).target = (Numeric.Adapter.rules t p.types).target := rfl
  let h₂ : p.viewRules.target = (Pattern.Linker.rulesWith p.patterns t p.types).target := rfl
  let owner := (Component.left h₂).trans (p.casePart (p.syntaxPart p.expressionPart))
  (Component.right h₁).trans owner

/-- Restricting the shapes of external declarations loses no derivation. -/
theorem Prepared.external_iff (p : Prepared t) (w s d pub v) :
    p.externalRules.declaration w s d pub v ↔ p.catalogues.declaration w s d pub v :=
  Proofs.external_iff p w s d pub v

theorem Prepared.catalogues_included (p : Prepared t) : p.catalogues.Included p.externalRules :=
  Proofs.catalogues_included p

def Prepared.cataloguePart (p : Prepared t) : Component p.catalogues p.rules p.types :=
  letI := p.types
  let j : Component p.catalogues p.externalRules p.types := {
    rules := p.catalogues_included
    declarationStep := by
      intros; rcases ‹_ ∨ _› with (no | no | no | no) | ((no | no | no | no) | no) | no <;> contradiction
    notes := .id
    primitives := ⟨fun _ => Sum.elim (Sum.elim Empty.elim (Sum.elim Empty.elim (Sum.elim Empty.elim Empty.elim))) id, by
      funext s x; rcases x with (e | e | e | e) | x
      · exact Empty.elim e
      · exact Empty.elim e
      · exact Empty.elim e
      · exact Empty.elim e
      · rfl⟩ }
  (j.trans (Component.right (a := p.numberRules) (b := p.externalRules) rfl)).trans p.externalPart

/-- Only the mathematical collection profile justifies the three Set
operations used by the registered pattern heads. -/
theorem Prepared.setPatternLaws (p : Prepared t) {m} (on : p.collections? = some m) :
    Library.Collections.Patterns.Laws p.carriers p.collections := by
  unfold Prepared.collections
  simp only [on, Option.bind_some, (m.supply p.types p.carriers p.results?).property]
  exact ⟨rfl, rfl, rfl⟩

def Prepared.setPatterns (p : Prepared t) {r} (inc : Component (Library.Collections.rules p.collections t) r p.types)
    (w : World) (hr : w.rules = some r) (hd : w.types = p.types) :
    Option (Library.Collections.Patterns.Support w.frame p.carriers p.collections) :=
  if on : p.collections?.isSome then
    let i := includeThrough (inc.includes hr hd) (Basis.onSelf (Library.Collections.model p.collections))
    some ⟨p.setPatternLaws (Option.some_get on).symm, ⟨hd, i⟩, w.listsIncludes hr rfl⟩
  else none

/-- A later projection can fix a residual type of a partially applied
function. Use the selector scheme only for constraints. Both operands
still check in the preceding world with the common grouping checks. -/
def Prepared.fieldArguments (p : Prepared t) {r} (inc : Component (Classes.Adapter.rules t) r p.types) :
    Hooks (some r) p.types where
  expressionGroup w hr _ ns ps go ls Γ δ e hint group :=
    match e with
    | ⟨span, .app f x⟩ => do
      guard (f.val matches .app ..)
      let .field receiver label := (Datatype.Adapter.projection ns ls x.val).getD x.val | none
      let sig ← p.groups.fieldScheme? ns label
      let ctx := (Classes.Adapter.inventory (inc.readNotes hr) ns).context
      let fuel := 4 * span.stop.offset + 1
      let hints := Classes.Adapter.hints w ctx ns ps ls Γ fuel
      let l := hints 1 f
      let μ ← Inference.solve l.equations
      guard (!(l.type.subst μ).vars.isEmpty)
      let h := hints l.next receiver
      let arg := Inference.Mono.var h.next
      let eq := (Inference.instantiate sig (h.next + 1), Inference.Pattern.arrow h.type arg)
      let right := Classes.Adapter.Hints.mk (h.next + 1 + sig.arity) arg (eq :: h.equations) h.hasOverload
      let b := (hint.map (Inference.Pattern.encode Inference.Pattern.rigid)).getD (.var 0)
      let (dom, cod) ← l.solveArrow right b
      guard (TupleShape.clear (.arr dom cod))
      return checkPolyApp fuel go δ f x dom cod group
    | _ => none

/-- Numerals and qualified recursion read the class log through the
same inclusion as the class installer. -/
def Prepared.expressionHooks (p : Prepared t) {r} (i : Component (p.coreRules.union p.termRules rfl) r p.types)
    (qualified : Hooks (some r) p.types)
    (full : Option (@Sugar.Full p.types _ (r.basis p.types).reference) := none)
    (sets : Option (Component (Library.Collections.rules p.collections t) r p.types) := none) :
    Hooks (some r) p.types :=
  let a := (p.groups.adapter t).combine p.numericDispatch rfl
  let h : p.coreRules.target = p.termRules.target := rfl
  let l : (Library.Lists.rules t).target = (Recursion.Source.policy t).target := rfl
  let k : (Library.Adapter.rules t p.types).target = ((Library.Lists.rules t).union (Recursion.Source.policy t) l).target := rfl
  let corePart := (Component.left h).trans i
  let scalar := p.scalarPart i
  let cls := p.classPart.trans i
  let listPart := (Component.right k).trans corePart
  let lists := Library.Lists.adapter t p.types r ((Component.left l).trans listPart)
  let allNat := p.predicates?.map fun q => Recursion.Iteration.ForallNat.ofModel q.val q.property
  let functions := Recursion.Source.hooksUsing ((Component.right l).trans listPart) (some cls.notes) allNat
    (some ⟨_, scalar, p.scalars.eq_types.symm⟩)
  let core := (p.libraryDispatch r scalar).orElse (lists.orElse functions)
  let numbers := Classes.Adapter.numerals cls scalar p.scalars.eq_types.symm
  let views v w hr hd := { p.classViews cls scalar v w hr hd with
    sets? := sets.bind (fun c => p.setPatterns c w hr hd) }
  let casesPart := p.viewHooks a (p.syntaxPart i) views full
  let classes := Classes.Adapter.hooks cls
  let more := classes.orElse (LocalMatch.Qualified.hooks p cls (p.syntaxPart i) views)
  let applications := (p.fieldArguments cls).orElse
    {classes with plan := more.plan, installKeys := more.installKeys, propose := more.propose}
  let bindings := qualified.orElse (casesPart.orElse applications)
  numbers.orElse (core.orElse bindings)

def Prepared.expressions (p : Prepared t) : Adapter (p.coreRules.union p.termRules rfl) p.types :=
  fun _ i => p.expressionHooks i {}

/-- The same tests and quantifier as in case checking and the structural
equality body. Factory keys are suggestions from the visible inventory.
Every successful verifier returns the required equation in this world. -/
def Prepared.verifyAt (p : Prepared t) {r} (i : Component p.rules r p.types)
    (full : Option (@Sugar.Full p.types _ (r.basis p.types).reference)) :
    Directives.Linker.SiteVerifier r p.types :=
  fun w hr hd s k sig c found b =>
    Directives.Linker.verify w k sig c found b <|>
    Library.Structural.Maybe.Default.verify w k sig c found b <|>
    Library.Lists.Inline.Check.verify w k sig c found b <|> do
      guard (k == ["List", "null"])
      let q ← full
      let casesPart := p.casePart (p.syntaxPart (p.expressionPart.trans i))
      let patterns := (Component.right (a := p.viewRules) (b := Pattern.Linker.rulesWith p.patterns t p.types) rfl).trans casesPart
      let tests := (Pattern.Linker.imports patterns hr hd).tests
      let keys := (Classes.Adapter.inventory ((p.classes.trans i).readNotes hr) s.visible).context.factories
      let env := Library.Lists.Inline.Check.NullImports.ofRuntime hd tests (fullThrough (w.includes hr hd) q)
      Library.Lists.Inline.Check.nullAt w env (keys.map Prod.fst) k sig c found b

open Directives.Linker in
/-- Preserve the directive policy and hook precedence. Only the search
for evidence of an existing symbol's equation is extended. -/
def Prepared.declarationHooks (p : Prepared t) {r} (i : Component p.sourceRules r p.types)
    (relations : Adapter (Indreln.Source.Adapter.policy t) p.types)
    (agreement : SiteVerifier r p.types) : Hooks (some r) p.types :=
  let tokens := (BooleanTokens.adapter t p.types).combine (Directives.Linker.Examples.quotations t p.types) rfl
  let h₁ : (OrderingTokens.rules t).target = (Field.rules p.groups t).target := rfl
  let h₂ : ((OrderingTokens.rules t).union _ h₁).target =
    ((BooleanTokens.rules t).union (Directives.Linker.Examples.combinators t) rfl).target := rfl
  let h₃ : (Indreln.Source.Adapter.policy t).target = (((OrderingTokens.rules t).union _ h₁).union _ h₂).target := rfl
  let dec := (Component.right (a := p.coreRules.union p.termRules rfl)
    (b := (Indreln.Source.Adapter.policy t).union _ h₃) rfl).trans i
  let dirs := (Component.right h₃).trans dec
  let sites := (Component.left h₂).trans dirs
  let order := OrderingTokens.adapter t p.types r ((Component.left h₁).trans sites)
  let combined := (Component.right h₁).trans sites
  let generic := hooksAt ((Field.functions p.groups t).trans combined) agreement
  let expressions := (Component.left (a := p.coreRules.union p.termRules rfl)
    (b := (Indreln.Source.Adapter.policy t).union _ h₃) rfl).trans i
  let views := (Component.left (a := p.viewRules) (b := Pattern.Linker.rulesWith p.patterns t p.types) rfl).trans
    (p.casePart (p.syntaxPart expressions))
  let data := (Component.left (a := p.groups.rules t) (b := Numeric.Adapter.rules t p.types) rfl).trans views
  let fields := Field.hooks combined data
  (relations r ((Component.left h₃).trans dec)).orElse
    ((order.orElse (fields.orElse generic)).orElse (tokens r ((Component.right h₂).trans dirs)))

/-- An ordinary application result also commits at the grouped entry
point. Otherwise a later inline handler can recursively check the
arguments before yielding to the earlier answer. -/
def earlyApplications {r D} (a : Hooks r D) : Hooks r D :=
  { a with
    expressionGroup w hr hd ns ps go ls Γ δ e hint group :=
      if e.val matches .app .. then a.runGroup w hr hd ns ps go ls Γ δ e hint group
      else a.expressionGroup w hr hd ns ps go ls Γ δ e hint group }

def Prepared.adapterWith (p : Prepared t) (relations : Adapter (Indreln.Source.Adapter.policy t) p.types) :
    Adapter p.rules p.types :=
  let basicAdapter : Adapter p.basicRules p.types := fun _ i =>
    Library.Basic.hooks (t := t) i.rules ((predicateMap p.predicates?).map (fullThrough i.primitives))
  let basic := basicAdapter.combine p.structural rfl
  let printers := (Library.Numbers.Sites.adapter p.numbers p.types).combine basic rfl
  let prim := printers.combine p.wordDispatch p.selected.symm
  fun r i =>
    let inventory := p.classes.trans i
    let qualified := Numeric.Adapter.Constrained.hooks (p.numericPart.trans i)
      inventory (p.qualifiedPart.trans i) p.vectors.symm
      (payload := some ⟨p.types, p.scalarPart (p.expressionPart.trans i), p.scalars.eq_types.symm⟩)
    let numPart : Component p.numberRules p.rules p.types :=
      (Component.left (a := p.numberRules) (b := p.externalRules) rfl).trans p.externalPart
    let num := p.numberAdapter r (numPart.trans i)
    let h : (p.printerRules.union p.wordRules p.selected.symm).target = (Library.Collections.rules p.collections t).target := rfl
    let catalogues := p.cataloguePart.trans i
    let same : (siteRules t).target = p.libraryRules.target := rfl
    let policy := (Component.left same).trans catalogues
    let both : (Directives.Linker.Carriers.rules t).target = (unavailableRules t).target := rfl
    let reps := Directives.Linker.Carriers.adapter t (if t == .hol then p.abstracts else [])
      r ((Component.left both).trans policy)
    let unavailablePart := (Component.right both).trans policy
    let targets : (Unavailable.Inactive.rules t).target = (Library.Collections.Unavailable.extendedRules t).target := rfl
    let fallback : (Directives.Linker.Fallback.rules t).target = ((Unavailable.Inactive.rules t).union _ targets).target := rfl
    let wait := Directives.Linker.Fallback.adapter t p.types r ((Component.left fallback).trans unavailablePart)
    let absent := (Component.right fallback).trans unavailablePart
    let missing := Unavailable.Inactive.adapter t p.types r ((Component.left targets).trans absent)
    let unavailable := Library.Collections.Unavailable.extendedHooks p.collections
      ((Component.right targets).trans absent) inventory
    let lib := (Component.right same).trans catalogues
    let keys := (Component.left h).trans lib
    let words := (Component.right (a := p.printerRules) (b := p.wordRules) p.selected.symm).trans keys
    let size := Library.Word.sizeHooksAt p.machine words inventory
    let collections := (Component.right h).trans lib
    let coll := Library.Collections.hooks p.collections collections inventory (some ⟨p.maps⟩)
    let basicPart : Component p.basicRules p.printerRules p.types :=
      (Component.left (a := p.basicRules) (b := structuralRules t (some p.groups)) rfl).trans
        (by unfold Prepared.printerRules; apply Component.right)
    let sitesPart := (Component.left (a := p.printerRules) (b := p.wordRules) p.selected.symm).trans keys
    let full := (predicateMap p.predicates?).map (fullThrough (basicPart.trans sitesPart).primitives)
    let bindings := p.expressionHooks (p.expressionPart.trans i) qualified full (some collections)
    let dec := p.declarationHooks (p.sourcePart.trans i) relations (p.verifyAt i full)
    -- Dedicated profiles check their own keys before a selected empty
    -- directive can mark an ordinary specification as unavailable.
    -- Only an ordinary unavailable default may defer. Bool and qualified
    -- bindings keep their dedicated checks ahead of the inline rules.
    let directives := reps.orElse (wait.orElse dec)
    let source := (earlyApplications bindings).orElse (missing.orElse directives)
    let imports := size.orElse (num.orElse ((prim r keys).orElse (unavailable.orElse coll)))
    protectSites (imports.orElse source)

def Prepared.adapter (p : Prepared t) : Adapter p.rules p.types :=
  p.adapterWith (Indreln.Source.Adapter.withPredicates t p.types p.realizer p.predicates?)

def Prepared.hooks (p : Prepared t) := p.adapter.hooks

/-- Entry point for clients that already have a checked parse. -/
def linkFiles (target : Surface.Target) (fs : List Surface.File)
    (full? : Option ((D : TypeModel) → Predicates D) := none)
    (reals? : Option (RealModel target) := none) (profile : Profile target := {}) :
    Check (Σ p : Prepared target, DevelopmentWith p.rules p.types fs) := do
  let p ← prepare target fs full? reals? profile
  return ⟨p, ← linkFilesWith p.rules p.types p.hooks fs⟩

section
attribute [local irreducible] Prepared.rules

/-- Retain the carrier choices, the exact parse and the common linker's
complete typed file chain. -/
structure Linked (target : Surface.Target) (sources : Sources) where
  prepared : Prepared target
  source : SourceDevelopmentWith prepared.rules prepared.types sources

end

variable {ss : Sources}

abbrev Linked.development (d : Linked t ss) := d.source.development

/-- At this job neither a dedicated Bool body nor a class-qualified
definition or replacement can compete with the ordinary inline rules. -/
abbrev OrdinaryInline (s : Scope) (node : Surface.DeclNode) (pub : Publication) : Prop :=
  s.path ≠ ["Bool"] ∧ pub.metadata = [] ∧ Classes.Adapter.replacement s node = none

def Linked.foreignSites (d : Linked t ss) := d.development.files.jobs.filter foreignSite

/-- Only expose substitutions whose source site has actually linked.
Preparing a larger batch, or choosing the same abstract carriers on a
target with no replacement, does not authorize expanding its types. -/
def Linked.substitutions (d : Linked t ss) :
    List (Directives.Linker.Carriers.Binding d.prepared.types d.prepared.groups.ledger.heads) :=
  if t == .hol then d.prepared.abstracts.filter fun b => d.development.files.jobs.any fun
    | .install s ⟨_, .directive (.typeRep .hol id _ rhs)⟩ p =>
      !(rhs.val matches .backend ..) && p.metadata.isEmpty &&
        p.subjects == [b.head.modulePath ++ [b.head.name]] && s.visible.typeAt (components id) == some b.head
    | _ => false
  else []

theorem Prepared.includesNumeric (p : Prepared t) : (Numeric.Adapter.rules t p.types).Included p.rules :=
  p.numericPart.rules

/-- Resolve a public family even when a size cannot be inferred from its type. -/
def Linked.specialize (d : Linked t ss) (path : Surface.Path) (sizes : List Nat) (args : List (Ty 0))
    (a : Ty 0) : Check (Numeric.Adapter.Imported d.development.world (publicNames d.development.exports)
      path sizes args a) := do
  let ns := publicNames d.development.exports
  let key ← ns.resolve path.root.span (components path)
  let i := Numeric.Adapter.Constrained.site d.prepared.classes d.prepared.qualifiedPart
    (w := d.development.world) d.development.files.extension.rules_eq
  if (i.table.lookup key.val).isSome || Numeric.Adapter.Constrained.marked ns key.val then
    reject path.root.span "use specializeQualified for a family with hidden dictionaries"
  else Numeric.Adapter.specialize d.prepared.includesNumeric d.development path sizes args a

/-- Instantiate at the source type, resolving the hidden dictionaries
from the final inventory. The result includes the class translation. -/
def Linked.specializeQualified (d : Linked t ss) (path : Surface.Path) (sizes : List Nat)
    (args : List (Ty 0)) (a : Ty 0) :=
  Numeric.Adapter.Constrained.specialize d.prepared.classes d.prepared.qualifiedPart d.development path sizes args a

/-- Link named files with independent certified interpretations. Explicit
predicate and real supplies take precedence over the corresponding profile fields. -/
def linkSources (target : Surface.Target) (sources : Sources)
    (full? : Option ((D : TypeModel) → Predicates D) := none)
    (reals? : Option (RealModel target) := none) (profile : Profile target := {}) : Check (Linked target sources) :=
  match h : parseSources sources with
  | .error e => .error e
  | .ok fs => do
    let ⟨p, b⟩ ← linkFiles target fs full? reals? profile
    return ⟨p, fs, h, b⟩

/-- Start with a subset of a prepared batch, retaining carriers needed later. -/
def Prepared.start (p : Prepared t) (sources : Sources) : Check (Linked t sources) :=
  (linkSourcesWith p.rules p.types p.hooks sources).map (Linked.mk p)

/-- Resume a development on its original carriers without replaying old files. -/
def linkAfter (prev : Linked t ss) (more : Sources) : Check (Linked t (ss ++ more)) :=
  match h : parseSources more with
  | .error e => .error e
  | .ok fs => do
    let b ← Elaboration.linkAfter prev.prepared.hooks prev.development fs
    return ⟨prev.prepared, prev.source.inputs ++ fs, by
      unfold parseSources
      simp only [List.mapM_append, ← parseSources.eq_1, prev.source.parsed, h]
      rfl, b⟩

end Silmaril.Logic.Lem.Standard
