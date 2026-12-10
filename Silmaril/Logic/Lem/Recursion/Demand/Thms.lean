module

public import Silmaril.Logic.Lem.Recursion.Demand.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Demand

public section

namespace Silmaril.Logic.Lem.Recursion

open Core

variable {I : TypeModel} {F : Fragment} {n k d : Nat} {S : Signature n k} {Γ : Ctx n d}
    {b : Ty n} {data : Hom Data.fragment F} {t : Term (F.sum S.fragment) Γ b} {r : Body F S Γ b}

/-- The recursive table is arbitrary. The scalar library gives conditionals
their intended interpretation, including at functional result types. -/
theorem Demand.eval (h : Demand data S t r) (M : Model (F.sum S.fragment))
    (std : (M.reduct Hom.left).reduct data = Data.model) (δ : TyEnv n) (ρ : Env δ Γ) :
    t.eval M δ ρ = r.run (M.reduct Hom.left) (S.table (M.reduct Hom.right) δ) ρ :=
  Proofs.demand_eval h M std δ ρ

end Silmaril.Logic.Lem.Recursion
