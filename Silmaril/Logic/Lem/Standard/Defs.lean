module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Thms
public import Silmaril.Logic.Lem.Recursion.Source.Hooks
public import Silmaril.Logic.Lem.Standard.Dispatch
public import Silmaril.Logic.Lem.Standard.Views

/-! # The standard Lem source linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard
open Core Elaboration

variable {t : Surface.Target}

def Prepared.realizer (p : Prepared t) : Indreln.Source.Adapter.Realizer p.types :=
  fun b => p.results?.bind fun results => p.layouts.realizeIn base p.witnesses results b

/-- A recognized form commits, including on an error. Library checks
precede general jobs. Patterns and collections share constructor views. -/
def Prepared.rules (p : Prepared t) : Rules :=
  let core := (Library.Adapter.rules t p.types).union (Recursion.Source.policy t) rfl
  let terms := p.syntaxRules.union (Classes.Adapter.rules t) rfl
  let directives := (Directives.Linker.rules t).union (Directives.Linker.Examples.combinators t) rfl
  let declarations := (Indreln.Source.Adapter.policy t).union directives rfl
  (core.union terms rfl).union declarations rfl

def Prepared.adapter (p : Prepared t) : Adapter p.rules p.types :=
  let core := p.libraryDispatch.combine (Recursion.Source.adapter t p.types) rfl
  let a := (p.groups.adapter t).combine p.numeric.val rfl
  let terms := (p.withViews a).combine (Classes.Adapter.adapter t p.types) rfl
  let directives := (Directives.Linker.adapter t p.types).combine
    (Directives.Linker.Examples.quotations t p.types) rfl
  let declarations := (Indreln.Source.Adapter.adapter t p.types p.realizer).combine directives rfl
  (core.combine terms rfl).combine declarations rfl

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
