module

public import Silmaril.Logic.Lem.Directives.Linker.Expression

public section
namespace Silmaril.Logic.Lem.Directives.Linker.Proofs
open Core Elaboration Indreln.Binders

variable {F : Fragment} {T : TypeModel} {n d : Nat} {Γ : Ctx n d}

theorem eval_insertBody (M : Model F) (r : Ref F n) (b : Body F r.scheme)
    (hb : b.value M = M r.scheme r.sym) (δ : TyEnv n) (ρ : Env δ Γ) :
    (insertBody r b).eval M δ ρ = r.eval M δ := by
  refine (eval_rename M δ (Inline.instantiate r.args (Δ := Fin.elim0) (fun i => i.elim0) b)
    (fun i => i.elim0) ρ).trans ?_
  apply eq_of_heq
  refine (Inline.eval_instantiate M δ r.args b _ _ (fun i => i.elim0) (fun i => i.elim0)).trans ?_
  exact (heq_of_eq (congrFun hb _)).trans (cast_heq _ _).symm

end Silmaril.Logic.Lem.Directives.Linker.Proofs
