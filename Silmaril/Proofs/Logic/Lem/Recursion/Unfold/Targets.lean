module

public import Silmaril.Logic.Lem.Recursion.Unfold.Targets

public section
namespace Silmaril.Logic.Lem.Recursion.Unfold.Proofs
open Core
variable (isa : Bool) (g : Family isa) (δ : TyEnv 2)

private theorem self {I : TypeModel} {F : Fragment} {t : Ty 2} (M : Model (F.sum (Spine.decl t))) :
    (Spine.self t).value M δ = M _ (.inr .fresh) δ :=
  eq_of_heq (Ref.eval_term _ _ M δ _)

private theorem left :
    @Term.value _ (types isa) _ _ (model isa g) (rawSides isa ()).1 δ = g δ :=
  self δ (model isa g)

private theorem right :
    @Term.value _ (types isa) _ _ (model isa g) (rawSides isa ()).2 δ = step isa δ (g δ) := by
  let _ := types isa
  exact Spine.bindSelf_eval (body isa).term (model isa g) δ (emptyEnv δ)

theorem unequal :
    letI := types isa
    (rawSides isa ()).1.value (model isa g) δ ≠ (rawSides isa ()).2.value (model isa g) δ := by
  rw [left, right]
  exact no_fixed_point isa δ (g δ)

private theorem data {D : TypeModel} {w : Elaboration.World} {r} (hr : w.rules = some r) (hd : w.types = D) :
    (w.runtimeAt hd).reduct w.data = Data.model := by
  cases hd
  exact w.dataLaw (by simp [hr])

private theorem choose_value :
    letI := types isa
    (choose.map (((world isa).data.comp Hom.left).comp Hom.left)).value (onDomain isa g) δ =
      (fun d a b f x => if (show Bool from d f x) then a f x else b f x) := by
  let _ := types isa
  rw [Term.value, Term.eval_map]
  change choose.value ((runtime isa).reduct (world isa).data) δ = _
  have hd := data (imports isa).2.files.extension.rules_eq (imports isa).2.files.extension.types_eq
  rw [show (runtime isa).reduct (world isa).data = Data.model from hd]
  rfl

private theorem mapped (v : Term (expanded isa) Fin.elim0 ty) :
    letI := types isa
    (v.map Hom.left).value (onDomain isa g) δ = v.value (model isa g) δ := by
  let _ := types isa
  exact Term.eval_map Hom.left (onDomain isa g) δ v (emptyEnv δ)

private theorem equation :
    letI := types isa
    (sides isa ()).1.value (onDomain isa g) δ = (sides isa ()).2.value (onDomain isa g) δ ↔
      ∀ f x, Acc (Follows (next isa δ f)) x → g δ f x = step isa δ (g δ) f x := by
  classical
  let _ := types isa
  let value {a : Ty 2} (v : Term (guarded isa) Fin.elim0 a) := v.value (onDomain isa g) δ
  let cond := choose.map (((world isa).data.comp Hom.left).comp Hom.left : Hom _ (guarded isa))
  change value ((rawSides isa ()).1.map Hom.left) =
    value cond (value (Spine.self domTy)) (value ((rawSides isa ()).2.map Hom.left))
      (value ((rawSides isa ()).1.map Hom.left)) ↔ _
  dsimp only [value, cond]
  rw [choose_value, self, mapped, mapped, left, right]
  change (g δ = (fun f x =>
    if decide (Acc (Follows (next isa δ f)) x) then step isa δ (g δ) f x else g δ f x)) ↔ _
  constructor
  · intro h f x a
    simpa only [decide_eq_true_eq, ite_eq_left a] using congrFun (congrFun h f) x
  · intro h; funext f x
    by_cases a : Acc (Follows (next isa δ f)) x
    · simp only [decide_eq_true_eq, ite_eq_left a]; exact h f x a
    · simp only [decide_eq_true_eq, ite_eq_right a]

theorem targets_iff :
    letI := types isa
    ClosedTargets (sides isa) (onDomain isa g) ↔ ∀ δ f x ys, Trace (next isa δ f) x ys → g δ f x = ys := by
  let _ := types isa
  rw [closedTargets_iff]
  constructor
  · intro h δ f
    exact (Unfold.guarded_iff ..).mp ((equation isa g δ).mp (h () δ) f)
  · intro h _ δ
    exact (equation isa g δ).mpr (fun f => (Unfold.guarded_iff ..).mpr (h δ f))

end Silmaril.Logic.Lem.Recursion.Unfold.Proofs
