module

public import Silmaril.Logic.Lem.Indreln.Source.Syntax.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Thms
import Silmaril.Logic.Lem.Reconstruction.Expression.Thms

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Syntax.Proofs
open Core
open Elaboration (World Frame Rules)
open Reconstruction.Expression (Installed)
variable {rs : List Surface.Relation} {rules : List Surface.Rule}

theorem source_relations {r : Rules} (own : Adapter.OwnsRelations r) {D inputs path ts}
    (d : Elaboration.DevelopmentWith r D inputs)
    (src : Elaboration.InSources inputs path (.relations ts rs rules)) (on : Elaboration.selected r.target ts) :
    Nonempty (Group r d.world path rs rules) := by
  obtain ⟨s, span, pub, pathEq, _, w, job, ext, _⟩ := d.adapted src on rfl
  obtain ⟨r', hr, hj⟩ := job.justified
  have hpol : some r = some r' :=
    d.files.extension.rules_eq.symm.trans (ext.rules_eq.trans (job.extension.rules_eq.trans hr))
  cases Option.some.inj hpol
  obtain ⟨prev, b, same, ha, e, f, hold, hi, hk⟩ := Adapter.represents_of_justified
    (own _ _ _ _ _ _ _ _ (hj.imp_right fun ⟨cs, h, _⟩ => ⟨cs, h⟩)) ext
  exact ⟨⟨w, hr, job.extension.comp ext, prev, same, s, pathEq, b, ha, e, f, hold, hi, hk⟩⟩

private def Primitives (f : Frame) : Prop :=
  letI := f.types
  f.runtime.reduct f.data = Data.model ∧ f.runtime.reduct f.lists = Lists.model

theorem laws {r v path} (g : Group r v path rs rules) (δ : TyEnv g.linked.ps.length) :
    letI := g.world.types
    Laws (c := context (Adapter.environment g.scope) g.world g.scope rs g.linked.ps g.linked.sig)
      g.world.runtime δ (Installed.interpret g.world.runtime δ) := by
  have enabled : g.before.rules.isSome := by rw [g.active]; rfl
  have before : Primitives g.before.frame := ⟨g.before.dataLaw enabled, g.before.listsLaw enabled⟩
  have here : Primitives g.world.frame := g.same ▸ before
  let _ := g.world.types
  exact ⟨here.1, here.2, Installed.realizes _ _⟩

end Silmaril.Logic.Lem.Indreln.Source.Syntax.Proofs
