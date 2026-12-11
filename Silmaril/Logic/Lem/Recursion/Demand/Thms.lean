module

public import Silmaril.Logic.Lem.Recursion.Demand.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Demand

public section

namespace Silmaril.Logic.Lem.Recursion

open Core Directives Indreln.Binders

variable {F : Fragment} {n k d l : Nat} {S : Signature n k} {Γ : Ctx n d} {Δ : Ctx n l} {a b : Ty n}

section

variable {I : TypeModel} {δ : TyEnv n} {m : Type → Type} [Monad m]
  (M : Model F) (f : Table S δ m)

theorem Body.run_subst (t : Body F S Γ b) (σ : Inline.Sub F Γ Δ) (ρ : Env δ Δ) :
    (t.subst σ).run M f ρ = t.run M f (fun i => (σ i).eval M δ ρ) :=
  Proofs.run_subst M f t σ ρ

/-- Also holds with missing answers, e.g. the bounded interpreter in Option. -/
theorem Body.run_choose [LawfulMonad m] (t : Body F S Γ .bool) (y z : Body F S Γ b) (ρ : Env δ Γ) :
    (t.choose y z).run M f ρ =
      (t.run M f ρ >>= fun v => if (show Bool from v) then y.run M f ρ else z.run M f ρ) :=
  Proofs.run_choose M f t y z ρ

end

variable {I : TypeModel} {F : Fragment} {n k d : Nat} {S : Signature n k} {Γ : Ctx n d}
    {b : Ty n} {data : Hom Data.fragment F} {t : Term (F.sum S.fragment) Γ b} {r : Body F S Γ b}

/-- The recursive table is arbitrary. The scalar library gives conditionals
their intended interpretation, including at functional result types. -/
theorem Demand.eval (h : Demand data S t r) (M : Model (F.sum S.fragment))
    (std : (M.reduct Hom.left).reduct data = Data.model) (δ : TyEnv n) (ρ : Env δ Γ) :
    t.eval M δ ρ = r.run (M.reduct Hom.left) (S.table (M.reduct Hom.right) δ) ρ :=
  Proofs.demand_eval h M std δ ρ

end Silmaril.Logic.Lem.Recursion
