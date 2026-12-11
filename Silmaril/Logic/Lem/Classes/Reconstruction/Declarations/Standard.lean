module

public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Read
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms

/-! # Whole-source evidence at an actual Standard installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
open Core Lem.Reconstruction
open Elaboration (World Extension Component Scope Publication Rules Sources)
open CrossTarget (Spine Scheduled.Site)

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

def scalarLanguage (p : Standard.Prepared t) (on : w.rules = some p.rules) (types : w.types = p.types) :
    Language w :=
  .imported on types p.scalars.eq_types.symm (p.scalarPart p.expressionPart)

def expandedLanguage (p : Standard.Prepared t) (on : w.rules = some p.rules) (types : w.types = p.types) :
    Language w :=
  .expanded on (Expression.Read.Combined.includesInline p)
    (fun ns ps fuel => Elaboration.synthUsing w (p.hooks.runGroup w on types) ns ps fuel)

/-- Try the vocabulary with the fewest import hypotheses first. The
same enclosing policy supplies proposals for hidden mixed bodies. -/
def standard? (p : Standard.Prepared t) (on : w.rules = some p.rules) (types : w.types = p.types)
    (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) (fuel := 512) :
    Option (Evidence p.classes on f s d pub) :=
  let go := fun ps => Elaboration.synthGroup w (p.hooks.runGroup w on types) s.visible ps fuel
  read? p.classes on f s d pub fuel .calls (some go) <|>
    read? p.classes on f s d pub fuel (expandedLanguage p on types) (some go) <|>
    read? p.classes on f s d pub fuel (scalarLanguage p on types) (some go)

def installation? (p : Standard.Prepared t) (on : w.rules = some p.rules) (types : w.types = p.types)
    (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) (fuel := 512) :
    Option {x : Whole.Installation (contract p.classes) f s d pub // law p.classes x} :=
  (standard? p on types f s d pub fuel).map fun g => ⟨g.installation, g.matches⟩

/-- Composes with other installation and expression readers without
changing the vocabulary of any ordinary definition or claim. -/
def installReader (p : Standard.Prepared t) (fuel := 512) :
    Whole.InstallReaderAt (law p.classes) (some p.rules) p.types :=
  fun {_ s d pub} hr hd i =>
    (installation? p hr hd i.extension s d pub fuel).map fun x => ⟨x.val, x.property⟩

def scheduled? {ss : Sources} (b : Standard.Linked t ss) (a : CrossTarget.Scheduled.Site (Spine.standard b).world)
    (fuel := 512) : Option (Evidence b.prepared.classes a.rules a.install.extension a.scope a.decl a.pub) :=
  standard? b.prepared a.rules a.types a.install.extension a.scope a.decl a.pub fuel

end Silmaril.Logic.Lem.Classes.Reconstruction.Declarations
