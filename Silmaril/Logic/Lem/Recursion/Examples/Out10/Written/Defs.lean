module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Thms
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Defs

/-! # All the original relation operands and the surviving Out10 exports -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10.Written
open Core Elaboration Reconstruction
open Indreln.Source
variable {w v : World} {s : Scope} {t : Surface.Target} {d : Surface.Decl} {pub : Publication}

/-- The issuing frames, both batches checked against the same earlier
symbols, and the original rule trees, including the pure mode request. -/
structure Reading (p : Standard.Prepared t) (w v : World) (s : Scope) (d : Surface.Decl) (pub : Publication) where
  on : w.rules = some (rules p)
  before : World
  same : w.frame = before.frame
  checked : Evidence t before s d
  publication : pub = advertised s d
  absent : v.vacant (key "eval")
  assignment : @Model before.types (Indreln.Source.Adapter.fragment checked.witnesses.group.linked)
  legal : Indreln.Source.Adapter.Interprets checked.witnesses.group.linked assignment
  after : v.frame = Indreln.Source.Adapter.frame checked.witnesses.group.linked assignment
  source : Syntax.Reading checked.original.group.linked
  generated : Syntax.Reading checked.witnesses.group.linked

variable {p : Standard.Prepared t} (a : Reading p w v s d pub) (f : Extension w v)

/-- Reuse the ordinary relation meaning for the actual batch and
its canonical symbols. Only the generated function is unavailable. -/
def Reading.batch : Coverage.Evidence w v s (witnessPart d) (Out10.publication s (witnessPart d)) :=
  ⟨rules p, a.on, a.before, a.same, a.checked.witnesses.group, a.checked.witnesses.published,
    a.checked.witnesses.advertised, a.assignment, a.legal, a.after, a.generated⟩

def Reading.clauses : Coverage.ClauseTrees w.frame s.visible a.checked.original.group.rules :=
  a.same.symm ▸ Coverage.clauseTrees a.source

def Reading.plan : Whole.Plan d := a.clauses.plan a.checked.original.group.original

def contract (p : Standard.Prepared t) : Whole.Contract :=
  fun {w v} _ s d pub q => ∃ a : Reading p w v s d pub, q = a.plan

def Reading.installation : Whole.Installation (contract p) f s d pub :=
  ⟨a.plan, ⟨a, rfl⟩, a.clauses.trees a.checked.original.group.original⟩

/-- A finite derivation in the original source, before removing any
generation request. Reindex only at the checked, equal telescopes. -/
abbrev Tables (T : TypeModel) (i : Comparison.Profile) :=
  (δ : TyEnv i.params) → Indreln.Relations T i.sig δ

def Reading.original {T : TypeModel} (M : Model a.before.frag) :
    Tables T (Comparison.profile a.checked.original.group.linked.block) :=
  fun δ i => {xs | Silmaril.Semantics.SOS.Derives
    (Syntax.ground M δ (Expression.Installed.interpret M δ) a.source.clauses) ⟨i, xs⟩}

def Reading.facts {T : TypeModel} (M : Model a.before.frag) :
    Tables T (Comparison.profile a.checked.witnesses.group.linked.block) :=
  (a.checked.sourceRules.profile.trans a.checked.witnessRules.profile.symm) ▸ a.original M

def Reading.specification : Development.PrimitiveRelation a.before.frag (Indreln.Source.Adapter.fragment a.checked.witnesses.group.linked) :=
  fun M Y =>
    letI := M.types
    Coverage.Inputs.specification a.batch M Y ∧
    ∀ i δ, Y _ (.rel i) δ = Indreln.characteristic (a.facts M.terms δ) i

def Reading.realizes (N : Interpretation v.frag) : Prop :=
  N.reduct (a.batch.embed f) ∈ (Development.primitives a.specification).admitted

def meaning (p : Standard.Prepared t) : Standard.Denotation.Whole.Meaning (contract p) :=
  fun {w v f s d pub} x N =>
    (∃ a : Reading p w v s d pub, x = a.installation f) ∧
    ∀ a : Reading p w v s d pub, x = a.installation f → a.realizes f N

open CrossTarget.Scheduled (sites)

/-- Both readings use the same model, restricted at the two original jobs. -/
def Describes {fs} {b : DevelopmentWith (rules p) p.types fs} (a : Site p b) (N : Interpretation b.world.frag) : Prop :=
  (∃ z ∈ sites b.files, z.job = .install a.recursive.scope ⟨a.recursive.loc, a.recursive.node⟩ a.recursive.pub ∧
    ∃ g : Nominal.Mutual.Whole.Group p.groups t z.install.extension z.scope z.decl z.pub,
      Nominal.Mutual.Whole.Inputs.Solves g (N.reduct z.suffix.hom)) ∧
  (∃ z ∈ sites b.files, z.job = .install a.scope a.decl a.pub ∧
    ∃ u : Reading p z.before z.after z.scope z.decl z.pub,
      u.realizes z.install.extension (N.reduct z.suffix.hom))

end Silmaril.Logic.Lem.Recursion.Examples.Out10.Written
