module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Thms
public import Silmaril.Logic.Lem.Reconstruction.Whole.Meaning
public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Models

public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Proofs
open Core Elaboration
variable {t : Surface.Target} {p : Standard.Prepared t} {v : World}
    {C : Whole.Contract} {L : Whole.Contract.Law C}

theorem origin (x : Whole.GoalTree (Guarded.alignment p L) v) (N : Interpretation x.claim.origin.frag)
    (h : x.claim.origin.types = N.types)
    (data : (N.reduct x.claim.origin.data).terms = @Data.model N.types)
    (lists : (N.reduct x.claim.origin.lists).terms = @Lists.model N.types)
    (ops : x.tree.Meets (Guarded.code p _ _ _) (Guarded.laws p _ _ _ h N.terms)) :
    x.claim.body.sentence.holds N ↔ x.Holds N (Guarded.meaningAt p _ _ _ h N.terms) := by
  obtain ⟨⟨k, kind, e, ns, w, b, f⟩, tree, agrees⟩ := x
  cases b <;> rename_i term
  all_goals
    let _ := N.types
    refine forall_congr' fun δ => forall_congr' fun ρ => ?_
    have sem := tree.eval_emit data lists (Guarded.realizes_model p _ _ _ h N.terms data δ) ops
    erw [agrees.emits (c := term.term) rfl] at sem
    exact iff_of_eq (congrArg (· = true) (congrFun sem ρ))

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
