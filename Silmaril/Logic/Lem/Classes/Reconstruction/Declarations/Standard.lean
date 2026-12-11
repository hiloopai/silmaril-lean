module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms

/-! # Whole-source evidence at an actual Standard installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
open Core Lem.Reconstruction
open Elaboration (World Extension Component Scope Publication Rules Sources Hooks)
open CrossTarget (Spine)
open CrossTarget.Scheduled (Site)

variable {t : Surface.Target} {w v : World}

/-- Use the same pre-existing scalar embedding as the numeral hook. -/
def Language.imported {D base : TypeModel} {policy : Rules} (on : w.rules = some policy)
    (types : w.types = D) (eq : D = Library.Scalar.types base)
    (scalar : Component (Library.Adapter.rules t base) policy D) : Language w :=
  let i : Component (Library.Adapter.rules t base) policy (Library.Scalar.types base) := eq ▸ scalar
  let lib := Elaboration.includeThrough (i.includes on (types.trans eq)) (Library.Adapter.ownBasis t base)
  .scalar lib (by
    intro r ok
    have same := Option.some.inj (ok.symm.trans on)
    subst r
    have target : t = policy.target := scalar.rules.1
    exact target ▸ scalar.rules)

variable {r : Rules}

def scalarLanguageWith (p : Standard.Prepared t) (inc : Component p.rules r p.types)
    (hr : w.rules = some r) (hd : w.types = p.types) : Language w :=
  .imported hr hd p.scalars.eq_types.symm ((p.scalarPart p.expressionPart).trans inc)

def expandedLanguageWith (p : Standard.Prepared t) (inc : Component p.rules r p.types)
    (hr : w.rules = some r) (hd : w.types = p.types) (hooks : Hooks (some r) p.types) : Language w :=
  .expanded hr (inc.rules.1 ▸ Expression.Read.Combined.includesInlineWith p inc)
    (fun ns ps fuel => Elaboration.synthUsing w (hooks.runGroup w hr hd) ns ps fuel)

def scalarLanguage (p : Standard.Prepared t) (on : w.rules = some p.rules) (types : w.types = p.types) :
    Language w :=
  scalarLanguageWith p (.refl _) on types

def expandedLanguage (p : Standard.Prepared t) (on : w.rules = some p.rules) (types : w.types = p.types) :
    Language w :=
  expandedLanguageWith p (.refl _) on types p.hooks

/-- Check the actual extension under this copy of Standard. Try the
smaller vocabularies first to keep their weaker model hypotheses.
Supplemental hooks propose children only. All retained rows must
still reconstruct the issued body under the same class history. -/
def standardWith? (p : Standard.Prepared t) (inc : Component p.rules r p.types)
    (hr : w.rules = some r) (hd : w.types = p.types)
    (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) (fuel := 512)
    (hooks : Hooks (some r) p.types := p.adapter r inc) :
    Option (Evidence (p.classes.trans inc) hr f s d pub) :=
  let cls := p.classes.trans inc
  let go := fun ps => Elaboration.synthGroup w (hooks.runGroup w hr hd) s.visible ps fuel
  read? cls hr f s d pub fuel .calls (some go) <|>
    read? cls hr f s d pub fuel (expandedLanguageWith p inc hr hd hooks) (some go) <|>
    read? cls hr f s d pub fuel (scalarLanguageWith p inc hr hd) (some go) <|>
    read? cls hr f s d pub fuel (.combined p inc hr hd hooks) (some go) rfl

def standard? (p : Standard.Prepared t) (on : w.rules = some p.rules) (types : w.types = p.types)
    (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) (fuel := 512) :
    Option (Evidence p.classes on f s d pub) :=
  standardWith? p (.refl _) on types f s d pub fuel p.hooks

def installation? (p : Standard.Prepared t) (on : w.rules = some p.rules) (types : w.types = p.types)
    (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) (fuel := 512) :
    Option {x : Whole.Installation (contract p.classes) f s d pub // law p.classes x} :=
  (standard? p on types f s d pub fuel).map fun g => ⟨g.installation, g.matches⟩

/-- Pass directly to `Guarded.readerWith` or `Whole.Bundle.ofInstall`.
The declaration budget is independent of the expression reader's. -/
def installReaderWith (p : Standard.Prepared t) (inc : Component p.rules r p.types) (fuel := 512)
    (hooks : Hooks (some r) p.types := p.adapter r inc) :
    Whole.InstallReaderAt (law (p.classes.trans inc)) (some r) p.types :=
  fun {_ s d pub} hr hd i =>
    (standardWith? p inc hr hd i.extension s d pub fuel hooks).map fun g => ⟨g.installation, g.matches⟩

def installReader (p : Standard.Prepared t) (fuel := 512) :
    Whole.InstallReaderAt (law p.classes) (some p.rules) p.types :=
  installReaderWith p (.refl _) fuel p.hooks

/-- Recover evidence for one job of a supplemented link. With a proof
of membership in its schedule, `scheduled` observes the source values
in a final admitted model of `Spine.ofCombined p inc hooks b`. -/
def scheduledWith? (p : Standard.Prepared t) (inc : Component p.rules r p.types)
    {ss : Sources} (b : Elaboration.SourceDevelopmentWith r p.types ss) (a : Site b.development.world)
    (fuel := 512) (hooks : Hooks (some r) p.types := p.adapter r inc) :
    Option (Evidence (p.classes.trans inc) (a.rules (d := Spine.ofCombined p inc hooks b))
      a.install.extension a.scope a.decl a.pub) :=
  let d := Spine.ofCombined p inc hooks b
  standardWith? p inc (a.rules (d := d)) (a.types (d := d)) a.install.extension a.scope a.decl a.pub fuel hooks

def scheduled? {ss : Sources} (b : Standard.Linked t ss) (a : Site (Spine.standard b).world)
    (fuel := 512) : Option (Evidence b.prepared.classes a.rules a.install.extension a.scope a.decl a.pub) :=
  scheduledWith? b.prepared (.refl _) b.source a fuel b.prepared.hooks

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
