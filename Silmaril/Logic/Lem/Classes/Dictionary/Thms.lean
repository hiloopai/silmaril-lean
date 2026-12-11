module

public import Silmaril.Logic.Lem.Classes.Dictionary.Defs
import Silmaril.Proofs.Logic.Lem.Classes.Dictionary.Eval

public section
namespace Silmaril.Logic.Lem.Classes
open Core

variable [TypeModel] {F : Fragment} {n d k : Nat} {Γ : Ctx n d}
  (M : Model F) (δ : TyEnv n) (ρ : Env δ Γ)

theorem Qualified.eval_apply (s : Qualified) (sym : F.Const s.lower) (σ : Fin s.plain.arity → Ty n)
    (ds : ∀ i, Term F Γ (s.domains σ i)) :
    (s.apply sym σ ds).eval M δ ρ =
      Curried.uncurry δ (s.domains σ) (s.plain.body.subst σ)
        (((Ref.mk s.lower sym σ).term (s.subst_lower σ)).eval M δ ρ)
        (fun i => (ds i).eval M δ ρ) := Term.eval_apps δ _ _ M ρ _ ds

namespace Dictionary

variable (ops : Hom Data.fragment F) (hm : M.reduct ops = Data.model) {ts : Fin k → Ty n}

include hm

theorem project_eval (t : Term F Γ (type ts)) (i : Fin k) :
    (project ops t i).eval M δ ρ = get δ (t.eval M δ ρ) i :=
  Proofs.project_eval ops M hm δ ρ t i

theorem get_pack (xs : ∀ i, Term F Γ (ts i)) (i : Fin k) :
    get δ ((pack ops xs).eval M δ ρ) i = (xs i).eval M δ ρ :=
  Proofs.get_pack ops M hm δ ρ xs i

theorem project_pack (xs : ∀ i, Term F Γ (ts i)) (i : Fin k) :
    (project ops (pack ops xs) i).eval M δ ρ = (xs i).eval M δ ρ :=
  (Proofs.project_eval ops M hm δ ρ _ i).trans (Proofs.get_pack ops M hm δ ρ xs i)

end Dictionary
end Silmaril.Logic.Lem.Classes
