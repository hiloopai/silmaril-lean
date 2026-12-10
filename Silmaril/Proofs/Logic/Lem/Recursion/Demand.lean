module

public import Silmaril.Logic.Lem.Recursion.Demand.Defs

public section

namespace Silmaril.Logic.Lem.Recursion.Proofs

open Core

variable {I : TypeModel} {F : Fragment} {n k d : Nat} {S : Signature n k} {Γ : Ctx n d}
    {b : Ty n} {data : Hom Data.fragment F} {t : Term (F.sum S.fragment) Γ b} {r : Body F S Γ b}

theorem demand_eval (h : Demand data S t r) (M : Model (F.sum S.fragment))
    (std : (M.reduct Hom.left).reduct data = Data.model) (δ : TyEnv n) (ρ : Env δ Γ) :
    t.eval M δ ρ = r.run (M.reduct Hom.left) (S.table (M.reduct Hom.right) δ) ρ := by
  induction h with
  | ordinary h => exact h.eval M δ ρ
  | branch _ _ _ hy hn =>
    have e : M.reduct (data.comp Hom.left) = Data.model := std
    simp only [conditional, Term.eval, Term.eval_map, e, hy, hn]
    rfl
  | call i arg _ ih =>
    rw [Term.eval_letIn, ih]
    simp only [Signature.apply, Term.eval, Term.eval_map, Signature.eval_function]
    rfl

end Silmaril.Logic.Lem.Recursion.Proofs
