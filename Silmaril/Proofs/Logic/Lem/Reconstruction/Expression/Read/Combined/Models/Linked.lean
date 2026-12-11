module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Thms
public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Models

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Proofs
open Core Elaboration
variable {t : Surface.Target}

open Development
open Classes.Reconstruction.Whole (Header Profile Body)
open Standard.Denotation.Whole (qualifiedEquations)
variable {w : World} {target reg fs} {b : Build target reg w fs} {I : InstallPolicy}
    {K : Development.Contract w.frag} {r : Rules} {D : TypeModel} {E : Profile r D}
    {inc : Component (Classes.Adapter.rules t) r D} (j : CrossTarget.Scheduled.Site b.world)
    (hj : j ∈ CrossTarget.Scheduled.sites b.files) {x : Header inc j.install.extension j.scope j.decl j.pub}
    (u : Body E x) (N : (linked b I K).Model)

include hj in
theorem qualified (ok : Condition (x.expr E).forms j.before.frag)
    (used : u.result.tree.Meets (x.expr E).code ok)
    (μ : ∀ δ, Handler (x.expr E).forms (@Site.Value _ N.val.types δ)) :
    letI := N.val.types
    let M := (N.val.reduct j.through.hom).terms
    M.reduct j.before.data = Data.model → M.reduct j.before.lists = Lists.model →
    (∀ δ, Realizes M δ (x.expr E).code ok (μ δ)) →
    ∃ c, j.after.lookup x.key = some ⟨x.q.lower, c⟩ ∧
      ∀ δ, qualifiedEquations inc E u (N.val.reduct j.suffix.hom) c δ (μ δ) := by
  let _ := N.val.types
  intro M hd hl law
  obtain ⟨pre, cut⟩ := Standard.Denotation.site_cut b hj
  let base := follow I pre K
  let mid := follow I j.install.extension base
  have adm : N.val ∈ (follow I j.suffix mid).admitted :=
    (cut.contract I K) ▸ N.property
  have step : N.val.reduct j.suffix.hom ∈ mid.admitted := by
    rw [← inclusion_hom I j.suffix mid]
    exact ((inclusion I j.suffix mid).reduct ⟨N.val, adm⟩).property
  obtain ⟨c, hc⟩ := u.added.stored.2.1
  have eq := u.added.equation I base hc step
  refine ⟨c, hc, fun δ => ⟨fun xs => ?_, u.focus.eval hd hl (law δ) used⟩⟩
  have ev := u.result.tree.eval_emit hd hl (law δ) used
  rw [u.result.emits] at ev
  refine (congrArg (fun z => Curried.uncurry δ _ x.sig.result z xs) (congrFun eq δ)).trans ?_
  exact (Classes.eval_abstractArgs M δ u.term _ xs).trans
    ((Classes.Reconstruction.Linked.namedTerm_eval x.q u.term M δ xs).symm.trans (congrFun ev _))

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Proofs
