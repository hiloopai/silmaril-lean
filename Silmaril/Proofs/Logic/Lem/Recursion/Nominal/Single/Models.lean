module

public import Silmaril.Logic.Lem.Recursion.Nominal.Single.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Single.Equations

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Single.Proofs
open Core Elaboration Standard.Denotation.Whole
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope} {w v : World}

private theorem global_value (M : @Model w.types w.frag) (δ : TyEnv 0)
    (a : Ty 0) (c : w.frag.Const ⟨0, a⟩) :
    letI := w.types
    (Indreln.Binders.global c).value M δ = M _ c δ :=
  letI := w.types
  eq_of_heq ((Ref.mk _ c Ty.param).eval_term a.subst_id M δ _)

private theorem argument_value (M : @Model w.types w.frag) (δ : TyEnv 0)
    {p} (u : Predicate.Argument w.frame p) :
    letI := w.types
    u.term.value M δ = earlier M δ u := by
  cases u with
  | unused => rfl
  | supplied c _ => exact global_value M δ _ c

private theorem body_value {d} (m : Matrix P t w s d) (M : @Model w.types w.frag) (c : m.Slot)
    (ok : M _ c = m.reference) (δ : TyEnv 0) :
    letI := w.types
    (m.body c).value M δ = m.fold M δ := by
  let _ := w.types
  cases m with
  | collect | traversal => exact (global_value M δ _ c).trans (congrFun ok δ)
  | predicate u _ _ _ _ _ g =>
    exact congrArg₂ (fun (f : Val δ u.program.helper → Val δ u.program.type) x => f x)
      ((global_value M δ _ c).trans (congrFun ok δ)) (argument_value M δ g)

variable {d : Surface.Decl} {p : Publication} {e : Extension w v}
    (j : Job P t e s d p) {policy : Development.InstallPolicy}

private theorem solves (N : @Model w.types v.frag)
    (inputs : j.Inputs (@Model.reduct w.types _ _ e.hom N))
    (saved : N _ j.symbol = @Term.value _ w.types _ _ (@Model.reduct w.types _ _ e.hom N) (j.matrix.body j.slot)) :
    j.Solves N := by
  let _ := w.types
  intro δ f
  erw [equations j.matrix _ inputs.1, saved, body_value j.matrix _ _ inputs.2]

theorem law (i : Reconstruction.Whole.Installation (contract P t) e s d p) (hit : Matches P t i) :
    inputLaw policy (meaning P t) i := by
  apply (input_iff i).mpr
  intro C N hn
  refine ⟨hit, fun j _ => ?_⟩
  have saved : letI := N.types; N.terms _ j.symbol = (j.matrix.body j.slot).value (N.terms.reduct e.hom) := by
    let _ := N.types
    rw [Standard.Denotation.stored policy e C j.free.1 j.found j.saved hn]
    exact funext fun δ => Term.eval_map e.hom _ δ _ _
  refine ⟨saved, ?_⟩
  rintro M rfl inputs
  exact solves j M inputs saved

theorem runtime (j : Job P t e s d p) : j.Solves (v.runtimeAt e.types_eq) := by
  let _ := w.types
  apply solves
  · rw [e.runtime_reduct]; exact j.runtime_inputs
  obtain ⟨⟨sc, c, hc, b, eq⟩, _, orig⟩ := j.saved
  cases Option.some.inj (hc.symm.trans j.found)
  have same : b = (j.matrix.body j.slot).map e.hom := eq_of_heq (Sigma.mk.inj orig).2
  subst b
  have atTypes {D : TypeModel} (h : v.types = D) :
      v.runtimeAt h _ j.symbol = @Term.value _ D _ _ (v.runtimeAt h) ((j.matrix.body j.slot).map e.hom) := by
    subst D; exact funext eq
  rw [atTypes]
  exact funext fun δ => Term.eval_map e.hom _ δ _ _

end Silmaril.Logic.Lem.Recursion.Nominal.Single.Proofs
