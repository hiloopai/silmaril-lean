module

public import Silmaril.Logic.Lem.CrossTarget.Alternatives.Check
public import Silmaril.Logic.Lem.CrossTarget.Grouping
public import Silmaril.Logic.Lem.CrossTarget.Identity
public import Silmaril.Logic.Lem.CrossTarget.Qualification

/-! # Joint checking of the HOL4 and Isabelle/HOL selections of a Lem batch -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration

variable {ss : Sources} {t : Surface.Target} {manual : Bool}

abbrev world (d : Standard.Linked t ss) := d.development.world
abbrev exports (d : Standard.Linked t ss) := publicNames d.development.exports
abbrev jobs (d : Standard.Linked t ss) := d.development.files.jobs

def aliases (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) : Aliases :=
  specAliases h.source.inputs ++ (jobs h ++ jobs i).flatMap jobAliases

def rows (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) :=
  (inventory h.source.inputs).map (Site.atPrimary (aliases h i))

/-- Both developments retain the exact parse, dependency order, source
obligations, checked code, declaration policies and designated runtimes. -/
structure Consistent (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss)
    (manual : Bool) : Prop where
  availability : Availability h.development i.development
  names : Unambiguous (aliases h i)
  owners : ∀ j ∈ jobs h ++ jobs i, owns (aliases h i) j
  source : Audit manual [] (rows h i)
  coverage : ∀ p ∈ declarations h.source.inputs, covered h i p
  qualified : QualifiedMatch h i
  typed : ∀ s ∈ rows h i, Typed s (profile (world h) s.key) (profile (world i) s.key)
    (((qualifications h).lookup s.key).map Qualification.plain) (fun _ => (groupedPair? h i s.key).isSome)
  installed : ∀ j ∈ jobs h ++ jobs i, ∀ k ∈ published j,
    Compatible (profile (world h) k) (profile (world i) k)
  publicScope : sameScope (exports h) (exports i)
  frozen : ∀ a ∈ jobs h, ∀ b ∈ jobs i,
    position a = position b → sameScope (scopeOf a) (scopeOf b)

structure Linked (ss : Sources) (manual : Bool := false) where
  hol : Standard.Linked .hol ss
  isa : Standard.Linked .isabelle ss
  consistent : Consistent hol isa manual

def Linked.owner (d : Linked ss manual) := primary (aliases d.hol d.isa)

/-- Can also check independently resumed Standard developments. -/
def compare (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) (manual : Bool := false) :
    Check (PLift (Consistent h i manual)) := do
  let av ← checkAvailability h.development i.development
  let as := aliases h i
  let names : PLift (Unambiguous as) ←
    if e : Unambiguous as then .ok ⟨e⟩ else reject default "conflicting source aliases"
  let sites := (inventory h.source.inputs).map (Site.atPrimary as)
  let src ← audit manual [] sites
  let cov ← checkAll (checkCoverage h i) (declarations h.source.inputs)
  let a := world h
  let b := world i
  let qualified ← checkQualifications h i sites
  let qs := qualifications h
  let typed ← checkAll (fun s => checkTyped s (profile a s.key) (profile b s.key)
    ((qs.lookup s.key).map Qualification.plain) (fun _ => (groupedPair? h i s.key).isSome)) sites
  let hs := jobs h
  let is := jobs i
  let owners ← checkAll (checkOwner as) (hs ++ is)
  let installed ← checkAll (fun j =>
    checkAll (fun k => checkCompatible k (location j) (profile a k) (profile b k)) (published j)) (hs ++ is)
  let scopes ← checkAll (fun j => checkAll (checkScope j) is) hs
  if pub : sameScope (exports h) (exports i) then
    return ⟨⟨av.down, names.down, owners.down, src.down, cov.down, qualified.down, typed.down, installed.down, pub, scopes.down⟩⟩
  else reject default "HOL4 and Isabelle/HOL export different source namespaces"

/-- Select each Standard profile at the corresponding target. The optional
predicate override applies to both links. Defaults keep the executable models. -/
def linkSources (ss : Sources) (manual : Bool := false)
    (full? : Option ((D : Core.TypeModel) → Standard.Predicates D) := none)
    (profile : (t : Surface.Target) → Standard.Profile t := fun _ => {}) : Check (Linked ss manual) := do
  let h ← (Standard.linkSources .hol ss full? (profile := profile .hol)).mapError fun e =>
    {e with message := "HOL4: " ++ e.message}
  let i ← (Standard.linkSources .isabelle ss full? (profile := profile .isabelle)).mapError fun e =>
    {e with message := "Isabelle/HOL: " ++ e.message}
  match compare h i manual with
  | .error e => .error e
  | .ok ok => .ok ⟨h, i, ok.down⟩

/-- A client may additionally demand availability on both targets. -/
def Linked.require (d : Linked ss manual) (name : Key) (sp : Surface.Span := default) :=
  CrossTarget.require (world d.hol) (world d.isa) (exports d.hol) (exports d.isa) name sp

/-- These declarations have no active selection in this run. This is
not a list of discarded source names. Inactive bindings still reserve names. -/
def Linked.inactive (d : Linked ss manual) : List (Key × Surface.Decl) :=
  (declarations d.hol.source.inputs).filter fun (_, x) => !active .hol x.val && !active .isabelle x.val

def observations (d : Standard.Linked t ss) : List (Key × Bool) :=
  d.development.claims.map fun c => (c.key, c.run)

end Silmaril.Logic.Lem.CrossTarget
