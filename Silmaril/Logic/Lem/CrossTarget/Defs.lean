module

public import Silmaril.Logic.Lem.CrossTarget.Unused.Defs
public import Silmaril.Logic.Lem.CrossTarget.Grouping
public import Silmaril.Logic.Lem.CrossTarget.Patterns.Defs
public import Silmaril.Logic.Lem.CrossTarget.Qualification

/-! # Joint checking of the HOL4 and Isabelle/HOL selections of a Lem batch -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Elaboration

variable {ss : Sources} {t : Surface.Target} {manual : Bool}

namespace Spine

def aliases (h : Spine .hol ss) (i : Spine .isabelle ss) : Aliases :=
  specAliases h.source.inputs ++ (jobs h ++ jobs i).flatMap jobAliases

def rows (h : Spine .hol ss) (i : Spine .isabelle ss) :=
  (jointInventory h i).map (Site.atPrimary (aliases h i))

/-- Scope, identity and signature checks for two selections. Ordinary
alternatives excluded by both selections require a separate recheck. -/
structure SelectionChecks (h : Spine .hol ss) (i : Spine .isabelle ss)
    (manual : Bool) : Prop where
  availability : Availability h.development i.development
  names : Unambiguous (aliases h i)
  owners : ∀ j ∈ jobs h ++ jobs i, owns (aliases h i) j
  source : Audit manual [] (rows h i)
  qualified : QualifiedMatch h i
  typed : ∀ s ∈ rows h i, Typed s (profile (world h) s.key) (profile (world i) s.key)
    (((qualifications h).lookup s.key).map Qualification.plain) (fun _ => (groupedPair? h i s.key).isSome)
    (fun _ => (Unused.atRow? h i s).isSome)
  installed : ∀ j ∈ jobs h ++ jobs i, ∀ k ∈ published j,
    Compatible (profile (world h) k) (profile (world i) k)
  publicScope : sameScope (exports h) (exports i)
  frozen : ∀ a ∈ jobs h, ∀ b ∈ jobs i,
    position a = position b → sameScope (scopeOf a) (scopeOf b)

/-- Keep the strict diagnostic order. Inspection can instead collect
the coverage gaps and continue checking signatures and frozen scopes. -/
def checkSelections {α : Type} (h : Spine .hol ss) (i : Spine .isabelle ss)
    (manual : Bool) (coverage : Unit → Check α) : Check {_a : α // SelectionChecks h i manual} := do
  let av ← checkAvailability h.development i.development
  let as := aliases h i
  let names : PLift (Unambiguous as) ←
    if e : Unambiguous as then .ok ⟨e⟩ else reject default "conflicting source aliases"
  let sites := (jointInventory h i).map (Site.atPrimary as)
  let src ← audit manual [] sites
  let cov ← coverage ()
  let a := world h
  let b := world i
  let qualified ← checkQualifications h i sites
  let qs := qualifications h
  let typed ← checkAll (fun s => checkTyped s (profile a s.key) (profile b s.key)
    ((qs.lookup s.key).map Qualification.plain) (fun _ => (groupedPair? h i s.key).isSome)
    (fun _ => (Unused.atRow? h i s).isSome)) sites
  let hs := jobs h
  let is := jobs i
  let owners ← checkAll (checkOwner as) (hs ++ is)
  let installed ← checkAll (fun j =>
    checkAll (fun k => checkCompatible k (location j) (profile a k) (profile b k)) (published j)) (hs ++ is)
  let scopes ← checkAll (fun j => checkAll (checkScope j) is) hs
  if pub : sameScope (exports h) (exports i) then
    return ⟨cov, ⟨av.down, names.down, owners.down, src.down, qualified.down, typed.down, installed.down, pub, scopes.down⟩⟩
  else reject default "HOL4 and Isabelle/HOL export different source namespaces"

end Spine

abbrev world (d : Standard.Linked t ss) := d.development.world
abbrev exports (d : Standard.Linked t ss) := publicNames d.development.exports
abbrev jobs (d : Standard.Linked t ss) := d.development.files.jobs

abbrev aliases (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) :=
  Spine.aliases (Spine.standard h) (Spine.standard i)

abbrev rows (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) :=
  Spine.rows (Spine.standard h) (Spine.standard i)

abbrev SelectionChecks (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) :=
  Spine.SelectionChecks (Spine.standard h) (Spine.standard i)

abbrev checkSelections {α : Type} (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) :=
  Spine.checkSelections (α := α) (Spine.standard h) (Spine.standard i)

def covered (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) : Key × Surface.Decl → Bool
  | (k, ⟨l, .value (.plain ts b)⟩) =>
    selected .hol ts || selected .isabelle ts ||
      ((bindingRhs b).any fun (x, rhs) => (otherPair? h i (k ++ [x.val]) l rhs).isSome) ||
      (Unused.checkPair (.standard h) (.standard i) k l ts b).isOk
  | (_, ⟨_, .value (.recursive ts _)⟩) => selected .hol ts || selected .isabelle ts
  | _ => true

def checkCoverage (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss)
    (p : Key × Surface.Decl) : Check (PLift (covered h i p)) :=
  if ok : covered h i p then .ok ⟨ok⟩
  else
    let names := (sites p.1 p.2).map Site.key
    let msg := s!"ordinary body selected by neither HOL4 nor Isabelle/HOL: {repr names}"
    match p.2.val with
    | .value (.plain ts b) =>
      match bindingRhs b with
      | some (x, rhs) =>
        let k := p.1 ++ [x.val]
        let result := if (Spine.onlyOCaml ts).isSome && (world h).vacant k && (world i).vacant k then
            (Unused.checkPair (.standard h) (.standard i) p.1 p.2.span ts b).map fun _ => ()
          else (checkOtherPair h i k p.2.span rhs).map fun _ => ()
        match result with
        | .error e => .error {e with message := msg ++ ". " ++ e.message}
        | .ok _ => reject p.2.span msg
      | none => reject p.2.span msg
    | _ => reject p.2.span msg

/-- Full joint acceptance also accounts for every excluded ordinary body. -/
structure Consistent (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) (manual : Bool) :
    Prop extends SelectionChecks h i manual where
  coverage : ∀ p ∈ declarations h.source.inputs, covered h i p

structure Linked (ss : Sources) (manual : Bool := false) where
  hol : Standard.Linked .hol ss
  isa : Standard.Linked .isabelle ss
  consistent : Consistent hol isa manual

def Linked.owner (d : Linked ss manual) := primary (aliases d.hol d.isa)

/-- Can also check independently resumed Standard developments. -/
def compare (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) (manual : Bool := false) :
    Check (PLift (Consistent h i manual)) :=
  let run := checkSelections h i manual fun _ => checkAll (checkCoverage h i) (declarations h.source.inputs)
  run.map fun x => ⟨⟨x.property, x.val.down⟩⟩

/-- Original ordinary declarations not accounted for by either
selection or by a paired recheck. Keep their source order and locations. -/
def coverageGaps (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) :=
  (declarations h.source.inputs).filter fun p => !covered h i p

/-- A successful inspection supplies the exact residual obligations.
It does not build a joint link. Non-coverage errors still fail. -/
def inspectCoverage (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle ss) (manual : Bool := false) :
    Check {xs // xs = coverageGaps h i ∧ SelectionChecks h i manual} :=
  let run := checkSelections h i manual (fun _ => .ok (⟨_, rfl⟩ : {xs // xs = coverageGaps h i}))
  run.map fun x => ⟨x.val.val, x.val.property, x.property⟩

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
