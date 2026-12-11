module

public import Silmaril.Logic.Lem.Standard.Denotation.Thms
public import Silmaril.Logic.Lem.Standard.Thms

/-! # Independent meanings for installed library calls -/

public section
namespace Silmaril.Logic.Lem.Standard.Denotation
open Core Elaboration CrossTarget.Scheduled

/-- Identify the original specification and justify the exported operation
from its catalogue template and the interpretation of *incoming* basis
symbols. The candidate carrier assignment need not be the linker's. -/
theorem external {t ss} (d : Linked t ss) {scope l x ascii ty} (e : Library.Adapter.Symbol)
    (job : Job.install scope ⟨l, .spec x ascii ty⟩ e.publication ∈ d.development.files.jobs)
    (owner : scope.key e.name = e.key)
    (i : Hom Library.Adapter.fragment (World.start d.prepared.rules d.prepared.types).frag)
    (syntaxEq : Stored d.development.world e.key (e.body.map (i.comp d.development.files.extension.hom)))
    (P : Development.InstallPolicy) (C : Development.Contract (World.start d.prepared.rules d.prepared.types).frag)
    (T : TypeModel) (N : @Model (Library.Scalar.types T) d.development.world.frag)
    (admitted : ⟨_, N⟩ ∈ (Development.linked d.development P C).contract.admitted)
    (basis : @Model.reduct (Library.Scalar.types T) _ _ (i.comp d.development.files.extension.hom) N =
      Library.Adapter.model T) :
    (∃ w, Library.Adapter.Origin t w scope ⟨l, .spec x ascii ty⟩ e) ∧
    ∃ c, d.development.world.lookup e.key = some ⟨e.scheme, c⟩ ∧
      ∀ δ, N _ c δ = e.meaning T δ := by
  obtain ⟨src, _, c, hc, _⟩ := d.external job owner
  have eq := template P d.development.files.extension C rfl hc e.body i syntaxEq admitted _ basis
  exact ⟨src, c, hc, fun δ => (congrFun eq δ).trans (e.eval T δ)⟩

end Silmaril.Logic.Lem.Standard.Denotation
