module

public import Silmaril.Logic.Lem.Pattern.Source.Thms
public import Silmaril.Logic.Lem.Pattern.Source.Read

/-! # Reconstructing strict matches from a datatype policy's pattern evidence -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype
open Core Elaboration Reconstruction.Expression

/-- Keep the resolver used by the component. Reconstruction checks
the proposed children against the actual saved code. -/
structure PatternReader (r : Rules) (D : TypeModel) where
  profile : Pattern.Linker.Profile
  part : Component (Pattern.Linker.rulesWith profile r.target D) r D
  evidence (w : World) (hr : w.rules = some r) (hd : w.types = D) : profile.Evidence w.frame

namespace PatternReader
variable {r : Rules} {D : TypeModel} (R : PatternReader r D) (w : World) (ns : Namespace) (ps : List String)

def resolver (hr : w.rules = some r) (hd : w.types = D) :=
  R.profile.resolver (R.evidence w hr hd) (Pattern.Linker.imports R.part hr hd) ns ps

structure Form (q : Site ps) {k : Nat} (cs : Fin k → Site ps) : Type 1 where
  hr : w.rules = some r
  hd : w.types = D
  tag : Pattern.Source.Form (R.resolver w ns ps hr hd) q cs

def code : Handler (R.Form w ns ps) (Site.Code w.frag) :=
  fun x => Pattern.Source.code (w.listsIncludes x.hr rfl) x.tag

def ready : Condition (R.Form w ns ps) w.frag :=
  fun x => Pattern.Source.strict x.tag

noncomputable def meaning (δ : TyEnv ps.length) : Handler (R.Form w ns ps) (@Site.Value _ w.types δ) :=
  fun x => Pattern.Source.meaning δ x.tag

theorem licensed : Licensed w ns (R.code w ns ps) (R.ready w ns ps) :=
  fun x bs ok => Pattern.Source.licensed R.part.rules x.hr _ _ _ x.tag bs ok

theorem realizes (δ : TyEnv ps.length) :
    letI := w.types
    Realizes w.runtime δ (R.code w ns ps) (R.ready w ns ps) (R.meaning w ns ps δ) :=
  fun x bs ok => Pattern.Source.realizes _ δ x.tag bs ok

def propose (hooks : Hooks (some r) D) (hr : w.rules = some r) (hd : w.types = D) (fuel : Nat) :
    Read.Proposer w (R.code w ns ps) (R.ready w ns ps) := fun q u => do
  let go := synthUsing w (hooks.runGroup w hr hd) ns ps fuel
  let a ← Pattern.Source.propose (R.resolver w ns ps hr hd) (w.listsIncludes hr rfl)
    (Pattern.Linker.lower go) q u
  return ⟨a.count, a.sites, ⟨hr, hd, a.tag⟩, a.children, a.emits, a.ready⟩

end PatternReader
end Silmaril.Logic.Lem.Datatype
