module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Thms
public import Silmaril.Logic.Lem.Library.Word.SizeLink
public import Silmaril.Logic.Lem.Recursion.Source.Hooks
public import Silmaril.Logic.Lem.Standard.Dispatch
public import Silmaril.Logic.Lem.Standard.Views

/-! # The standard Lem source linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard
open Core Elaboration

variable {t : Surface.Target}

def Prepared.realizer (p : Prepared t) : Indreln.Source.Adapter.Realizer p.types :=
  fun b => p.results?.bind fun results => p.layouts.realizeIn (base p.size) p.witnesses results b

def Prepared.coreRules (p : Prepared t) :=
  (Library.Adapter.rules t p.types).union ((Library.Lists.rules t).union (Recursion.Source.policy t) rfl) rfl

def Prepared.termRules (p : Prepared t) :=
  p.syntaxRules.union (Classes.Adapter.rules t) rfl

def Prepared.classPart (p : Prepared t) :
    Component (Classes.Adapter.rules t) (p.coreRules.union p.termRules rfl) p.types :=
  (Component.right (a := p.syntaxRules) (b := Classes.Adapter.rules t) rfl).trans
    (Component.right (a := p.coreRules) (b := p.termRules) rfl)

def Prepared.primitiveRules (p : Prepared t) :=
  (p.numbers.rules.union p.wordRules p.selected.symm).union
    ((Library.Numbers.Sites.rules p.numbers).union ((Library.Basic.rules t).union (Library.Structural.rules t) rfl) rfl) rfl

def Prepared.wordPart (p : Prepared t) : Component p.wordRules p.primitiveRules p.types :=
  (Component.right (a := p.numbers.rules) (b := p.wordRules) p.selected.symm).trans
    (by unfold Prepared.primitiveRules; apply Component.left)

/-- A recognized form commits, including on an error. Library checks
precede general jobs. Patterns and collections share constructor views. -/
def Prepared.sourceRules (p : Prepared t) : Rules :=
  let tokens := (Directives.Linker.BooleanTokens.rules t).union (Directives.Linker.Examples.combinators t) rfl
  let sites := (Directives.Linker.OrderingTokens.rules t).union (Directives.Linker.rules t) rfl
  let directives := sites.union tokens rfl
  let declarations := (Indreln.Source.Adapter.policy t).union directives rfl
  (p.coreRules.union p.termRules rfl).union declarations rfl

def Prepared.catalogues (p : Prepared t) :=
  p.primitiveRules.union (Library.Collections.rules p.collections t) rfl

/-- All the external catalogues are declaration-only. Keep the two
expression judgments unchanged when new catalogues are installed. -/
def Prepared.rules (p : Prepared t) :=
  let external := { p.catalogues with expression := p.numbers.rules.expression, step := p.numbers.rules.step }
  external.union p.sourceRules rfl

def Prepared.cataloguePart (p : Prepared t) : Component p.catalogues p.rules p.types :=
  let external := { p.catalogues with expression := p.numbers.rules.expression, step := p.numbers.rules.step }
  let j : Component p.catalogues external p.types := {
    rules := by
      refine ⟨rfl, ?_, by intros; assumption, ?_⟩ <;> intros <;>
        rcases ‹_ ∨ _› with ((no | no) | no | no | no) | no <;> contradiction
    declarationStep := by intros; assumption
    notes := .id
    primitives := (Component.refl (D := p.types) p.catalogues).primitives }
  j.trans (by unfold Prepared.rules; unfold external; apply Component.left)

/-- Numerals require the scalar payload and the class inventory in the
same world. Both inclusions follow the ones used by the installers. -/
def Prepared.expressions (p : Prepared t) : Adapter (p.coreRules.union p.termRules rfl) p.types :=
  let lists := (Library.Lists.adapter t p.types).combine (Recursion.Source.adapter t p.types) rfl
  let core := p.libraryDispatch.combine lists rfl
  let a := (p.groups.adapter t).combine p.numericDispatch rfl
  let terms := (p.withViews a).combine (Classes.Adapter.adapter t p.types) rfl
  fun r i =>
    let h : p.coreRules.target = p.termRules.target := rfl
    let lib : Component (Library.Adapter.rules t p.types) p.coreRules p.types :=
      Component.left (a := Library.Adapter.rules t p.types) (b := (Library.Lists.rules t).union (Recursion.Source.policy t) rfl) rfl
    let numbers := Classes.Adapter.numerals (p.classPart.trans i)
      (lib.trans ((Component.left h).trans i)) p.scalars.eq_types.symm
    numbers.orElse ((core.combine terms rfl) r i)

def Prepared.adapterWith (p : Prepared t) (relations : Adapter (Indreln.Source.Adapter.policy t) p.types) :
    Adapter p.rules p.types :=
  let tokens := (Directives.Linker.BooleanTokens.adapter t p.types).combine
    (Directives.Linker.Examples.quotations t p.types) rfl
  let sites := (Directives.Linker.OrderingTokens.adapter t p.types).combine (Directives.Linker.adapter t p.types) rfl
  let directives := sites.combine tokens rfl
  let declarations := relations.combine directives rfl
  let source := p.expressions.combine declarations rfl
  let cls : Component (Classes.Adapter.rules t) p.sourceRules p.types :=
    p.classPart.trans (by unfold Prepared.sourceRules; apply Component.left)
  let basic := (Library.Basic.adapter t p.types).combine (Library.Structural.adapter t p.groups) rfl
  let printers := (Library.Numbers.Sites.adapter p.numbers p.types).combine basic rfl
  let prim := (p.numberAdapter.combine p.wordDispatch p.selected.symm).combine printers rfl
  fun r i =>
    let main : Component p.sourceRules p.rules p.types := by unfold Prepared.rules; apply Component.right
    let shared := main.trans i
    let h : p.primitiveRules.target = (Library.Collections.rules p.collections t).target := rfl
    let lib := p.cataloguePart.trans i
    let keys := (Component.left h).trans lib
    let inventory := cls.trans shared
    let size := Library.Word.sizeHooksAt p.machine (p.wordPart.trans keys) inventory
    let coll := Library.Collections.hooks p.collections ((Component.right h).trans lib) inventory (some ⟨p.maps⟩)
    protectSites (size.orElse ((prim r keys).orElse (coll.orElse (source r shared))))

def Prepared.adapter (p : Prepared t) : Adapter p.rules p.types :=
  p.adapterWith (Indreln.Source.Adapter.adapter t p.types p.realizer)

def Prepared.hooks (p : Prepared t) := p.adapter.hooks

/-- Entry point for clients that already have a checked parse. -/
def linkFiles (target : Surface.Target) (fs : List Surface.File) :
    Check (Σ p : Prepared target, DevelopmentWith p.rules p.types fs) := do
  let p ← prepare target fs
  return ⟨p, ← linkFilesWith p.rules p.types p.hooks fs⟩

/-- Retain the carrier choices, the exact parse and the common linker's
complete typed file chain. -/
structure Linked (target : Surface.Target) (sources : Sources) where
  prepared : Prepared target
  source : SourceDevelopmentWith prepared.rules prepared.types sources

variable {ss : Sources}

abbrev Linked.development (d : Linked t ss) := d.source.development

def Linked.foreignSites (d : Linked t ss) := d.development.files.jobs.filter foreignSite

theorem Prepared.includesNumeric (p : Prepared t) : (Numeric.Adapter.rules t p.types).Included p.rules := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> intros <;> exact .inr (.inl (.inr (.inl (.inl (.inl (.inr (by assumption)))))))

/-- Resolve a public family even when a size cannot be inferred from its type. -/
def Linked.specialize (d : Linked t ss) (path : Surface.Path) (sizes : List Nat) (args : List (Ty 0))
    (a : Ty 0) : Check (Numeric.Adapter.Imported d.development.world (publicNames d.development.exports)
      path sizes args a) :=
  Numeric.Adapter.specialize d.prepared.includesNumeric d.development path sizes args a

def linkSources (target : Surface.Target) (sources : Sources) : Check (Linked target sources) :=
  match h : parseSources sources with
  | .error e => .error e
  | .ok fs => do
    let ⟨p, b⟩ ← linkFiles target fs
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
