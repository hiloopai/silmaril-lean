module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Permutation

namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Proofs
open Core Indreln.Binders

public theorem permutation {n d k : Nat} {D : TypeModel} {F : Fragment}
    {Γ : Ctx n d} {Δ : Ctx n k} (p : Permutation Γ Δ) {a : Ty n}
    (M : @Model D F) (δ : TyEnv n) (t : Term F Fin.elim0 (Ty.arrows Γ a)) :
    (p.code t).value M δ = p.values δ (t.value M δ) := by
  apply (Datatype.uncurried δ Δ a).injective
  funext xs
  change Curried.uncurry δ Δ a _ xs = Curried.uncurry δ Δ a _ xs
  rw [p.observe]
  let empty : Ctx n 0 := Fin.elim0
  let ρ : Env δ empty := fun j => j.elim0
  have args : (fun j => ((p.ren.comp (inner empty Δ)).var j).eval M δ (extend ρ xs)) = p.ren.pull xs := by
    funext j; rw [eval_var, pull_comp, pull_inner]
  unfold Permutation.code Term.value
  erw [Classes.eval_abstractArgs, Term.eval_apps, args, eval_rename, pull_outer]

end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Proofs
