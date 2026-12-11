module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Constrained.Read
public import Silmaril.Logic.Lem.Standard.Defs

/-! # Reading family calls with class dictionaries in the preceding world -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole.Clients.Qualified
open Elaboration (World Namespace Rules Component)
open Reconstruction.Expression
variable {t : Surface.Target} (p : Standard.Prepared t) (w : World) (ns : Namespace) (ps : List String)

def site {r : Rules} (i : Component p.rules r p.types) (hr : w.rules = some r) :
    Adapter.Constrained.Site w :=
  Adapter.Constrained.site (p.classes.trans i) (p.qualifiedPart.trans i) hr

/-- The two tables must come from the same Standard component.
Children are the original ordered operands of the call. -/
structure Form (q : Site ps) {n : Nat} (qs : Fin n → Site ps) where
  policy : Rules
  part : Component p.rules policy p.types
  on : w.rules = some policy
  tag : Meaning.Constrained.Form (site p w part on) ns ps q qs

def code : Handler (Form p w ns ps) (Site.Code w.frag) :=
  fun op => Meaning.Constrained.code op.tag

def ready : Condition (Form p w ns ps) w.frag :=
  fun op => Meaning.Constrained.ready op.tag

theorem licensed : Licensed w ns (code p w ns ps) (ready p w ns ps) :=
  fun op => Meaning.Constrained.licensed (p.qualifiedPart.trans op.part).rules op.tag

def meaning {D : Core.TypeModel} (M : @Core.Model D w.frag) (δ : Core.TyEnv ps.length) :
    Handler (Form p w ns ps) (@Site.Value ps D δ) :=
  fun op => Meaning.Constrained.meaning M δ op.tag

theorem realizes {D : Core.TypeModel} (M : @Core.Model D w.frag) (δ : Core.TyEnv ps.length)
    (data : M.reduct w.data = Core.Data.model) :
    Realizes M δ (code p w ns ps) (ready p w ns ps) (meaning p w ns ps M δ) :=
  fun op => Meaning.Constrained.realizes M δ data op.tag

theorem designated (δ : Core.TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (code p w ns ps) (ready p w ns ps) (meaning p w ns ps w.runtime δ) :=
  fun op => realizes p w ns ps _ δ (w.dataLaw (by rw [op.on]; rfl)) op

def proposer {r : Rules} (i : Component p.rules r p.types) (hr : w.rules = some r) (fuel : Nat) :
    Read.Proposer w (code p w ns ps) (ready p w ns ps) :=
  let next := Meaning.Constrained.proposer (ps := ps) (site p w i hr) ns fuel
  fun q u => (next q u).map fun a =>
    ⟨a.count, a.sites, ⟨r, i, hr, a.tag⟩, a.children, a.emits, a.ready⟩

end Silmaril.Logic.Lem.Numeric.Source.Whole.Clients.Qualified
