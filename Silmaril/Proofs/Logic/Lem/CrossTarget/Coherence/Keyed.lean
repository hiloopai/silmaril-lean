module

public import Silmaril.Logic.Lem.CrossTarget.Coherence.Keyed

public section
namespace Silmaril.Logic.Lem.CrossTarget.Coherence.Proofs
open Core Classes Indreln.Binders
open Elaboration (World)
variable {w : World} {q : Qualified} {rs ts : List (Entry w.frag)}
    {r : Ref (source w.frag) q.plain.arity} {keys : Keys r} (hw : w.rules.isSome)

include hw in
private theorem eval_choices (xs : Choices w q rs r keys) (δ : TyEnv q.plain.arity)
    (ds : @Env _ _ w.types δ (q.domains Ty.param)) :
    letI := w.types
    ∃ vs, KeyedValues w q rs r keys δ ds vs ∧
      Curried.uncurry δ (q.domains Ty.param) r.type ((Choices.body w q rs r keys xs).value w.runtime δ) ds =
        Symbol.meaning w.runtime δ r.sym r.args vs := by
  let _ := w.types
  let ρ := extend (Γ := Fin.elim0) (fun j => j.elim0) ds
  refine ⟨fun i => (xs i).val.eval w.runtime δ ρ,
    fun i v => (xs i).property.eval_iff w.runtime δ ρ v, ?_⟩
  unfold Choices.body Term.value
  erw [eval_abstractArgs]
  exact Symbol.eval_lower (w.dataLaw hw) r.sym r.args _ ρ

include hw in
theorem keyed (xs : Choices w q rs r keys) (ys : Choices w q ts r keys)
    (eq : letI := w.types
      (Choices.body w q rs r keys xs).value w.runtime = (Choices.body w q ts r keys ys).value w.runtime) :
    KeyedAgreement w q rs ts r keys := by
  intro δ ds
  obtain ⟨us, hu, ex⟩ := eval_choices hw xs δ ds
  obtain ⟨vs, hv, ey⟩ := eval_choices hw ys δ ds
  exact ⟨us, vs, hu, hv, by rw [← ex, ← ey, eq]⟩

end Silmaril.Logic.Lem.CrossTarget.Coherence.Proofs
