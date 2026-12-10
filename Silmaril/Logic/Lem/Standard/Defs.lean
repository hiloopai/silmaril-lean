module

public import Silmaril.Logic.Lem.Library.Adapter.Defs
public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Hooks
public import Silmaril.Logic.Lem.Sugar.Adapter.Standard

/-! # The standard Lem source linker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard
open Core Elaboration

/-- The unnamed scalar and collection operators agree on one type table. -/
@[instance_reducible] def base := TypeModel.unit.bind Sugar.Sets.head Sugar.Sets.meaning

structure Prepared (target : Surface.Target) where
  table : TypeModel
  sets : Sugar.Sets.Realizes (Library.Scalar.types table)

variable {t : Surface.Target}

@[instance_reducible] def Prepared.types (p : Prepared t) := Library.Scalar.types p.table

/-- Leftmost recognition commits, including on errors. Each component
contributes its independent rules and its reference interpretation. -/
def Prepared.rules (p : Prepared t) : Rules :=
  (((Library.Adapter.rules t p.table).union (Recursion.Source.policy t) rfl).union
    (Pattern.Linker.rules t p.types) rfl).union (Sugar.Adapter.standardRules t p.sets) rfl

def Prepared.adapter (p : Prepared t) : Adapter p.rules p.types :=
  (((Library.Adapter.adapter t p.table).combine (Recursion.Source.adapter t p.types) rfl).combine
    (Pattern.Linker.adapter t p.types) rfl).combine (Sugar.Adapter.standard t p.sets) rfl

def Prepared.hooks (p : Prepared t) := p.adapter.hooks

def prepare (target : Surface.Target) (_inputs : List Surface.File) : Check (Prepared target) :=
  if Library.Adapter.prover target then
    .ok ⟨base, Sugar.Sets.realizes_bind .unit⟩
  else reject default "expected a HOL or Isabelle target"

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

def linkSources (target : Surface.Target) (sources : Sources) : Check (Linked target sources) :=
  match h : parseSources sources with
  | .error e => .error e
  | .ok fs => do
    let ⟨p, b⟩ ← linkFiles target fs
    return ⟨p, fs, h, b⟩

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
