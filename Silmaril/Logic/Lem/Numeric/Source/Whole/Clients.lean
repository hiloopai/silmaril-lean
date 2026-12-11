module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Clients.Qualified
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Calls
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded

/-! # Read plain and qualified numeric family uses in a whole Lem file -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole.Clients
open Elaboration (World Namespace Rules Component Hooks)
open Reconstruction.Expression
open Read.Combined
open Meaning (Instances)

variable {t : Surface.Target} (p : Standard.Prepared t) (w : World) (ns : Namespace) (ps : List String)

abbrev forms : Forms ps :=
  Forms.sum (Instances (Instances.present w.frame) ns ps)
    (Forms.sum (Qualified.Form p w ns ps) (Guarded.Form p w ns ps))

def code : Handler (forms p w ns ps) (Site.Code w.frag) :=
  Handler.sum Instances.code (Handler.sum (Qualified.code p w ns ps) (Guarded.code p w ns ps))

def ready : Condition (forms p w ns ps) w.frag :=
  Condition.sum (Instances.ready w ns) (Condition.sum (Qualified.ready p w ns ps) (Guarded.ready p w ns ps))

theorem licensed {r : Rules} (i : Component p.rules r p.types) (hr : w.rules = some r) :
    Licensed w ns (code p w ns ps) (ready p w ns ps) :=
  Licensed.sum (Instances.licensed (Adapter.calls (p.numericPart.trans i).rules hr) (Instances.ready w ns))
    (Licensed.sum (Qualified.licensed p w ns ps) (Guarded.licensed p w ns ps))

noncomputable def meaning (δ : Core.TyEnv ps.length) : Handler (forms p w ns ps) (@Site.Value ps w.types δ) :=
  Handler.sum (Instances.value (Instances.interpretation (w := w.frame) w.runtime) δ)
    (Handler.sum (Qualified.meaning p w ns ps w.runtime δ) (Guarded.meaning p w ns ps δ))

theorem realizes (δ : Core.TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (code p w ns ps) (ready p w ns ps) (meaning p w ns ps δ) :=
  letI := w.types
  Realizes.sum (Instances.realizes (w := w.frame) w.runtime δ (Instances.ready w ns))
    (Realizes.sum (Qualified.designated p w ns ps δ) (Guarded.realizes p w ns ps δ))

abbrev profile (C : Reconstruction.Whole.Contract) : Reconstruction.Whole.Profile := ⟨forms p, C⟩

abbrev alignment {C : Reconstruction.Whole.Contract} (L : Reconstruction.Whole.Contract.Law C) :
    Reconstruction.Whole.Alignment (profile p C) := ⟨code p, ready p, L⟩

/-- The family proposer checks the sizes and exact symbol in the preceding
world. For a qualified call, recheck the hidden dictionaries and
read the ordered operands with the same mixed profile. -/
def readerWith {r : Rules} (i : Component p.rules r p.types)
    {C : Reconstruction.Whole.Contract} {L : Reconstruction.Whole.Contract.Law C}
    (install : Reconstruction.Whole.InstallReaderAt L (some r) p.types)
    (fuel := 256) (pick : ∀ u, Instances.Sizes u := Instances.inferSizes)
    (hooks : Hooks (some r) p.types := p.adapter r i) :
    Reconstruction.Whole.ReaderAt (alignment p L) (some r) p.types where
  expression u hr hd names params :=
    let rest := (Qualified.proposer p u names params i hr fuel).sum
      (Guarded.proposerWith p u names params i hr hd fuel hooks)
    Read.read u names _ _ ((Instances.proposer u names (pick u)).sum rest).step fuel
  install := install

def reader {C : Reconstruction.Whole.Contract} {L : Reconstruction.Whole.Contract.Law C}
    (install : Reconstruction.Whole.InstallReaderAt L (some p.rules) p.types)
    (fuel := 256) (pick : ∀ u, Instances.Sizes u := Instances.inferSizes) :
    Reconstruction.Whole.ReaderAt (alignment p L) (some p.rules) p.types :=
  readerWith p (.refl _) install fuel pick

end Silmaril.Logic.Lem.Numeric.Source.Whole.Clients
