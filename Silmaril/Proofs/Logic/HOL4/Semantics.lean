module

public import Silmaril.Logic.HOL4.Defs

public section

namespace Silmaril.Proofs.Logic.HOL4

open Silmaril.Logic Silmaril.Logic.HOL4

variable {O : TypeOps} {S : Signature O}

theorem restrict_toKernel (M : Model S) : M.toKernel.restrict S = M := by
  cases M with
  | mk F vs =>
      unfold KernelModel.restrict
      congr 1
      funext q s h σ
      change (Model.mk F vs).total ⟨q, s, σ⟩ = vs q s h σ
      exact dite_eq_left h

theorem eval_lower (K : KernelModel O) {Γ : List (Ty O 0)} {A : Ty O 0}
    (t : Term S Γ A) (ν : @HOL.FreeEnv _ K.families.toHOL) (ρ : Env K.families Γ) :
    @HOL.Eval _ _ K.families.toHOL K.terms _ (context Γ) ν ρ t.lower.tm A.lower
      (t.denote (K.restrict S) ρ) := by
  letI := K.families.toHOL
  letI := K.terms
  induction t with
  | var v => exact .bv ν ρ (Fam.kinded _) v.lookup
  | const c _ => exact .prim rfl ν ρ
  | app _ _ hf hx => exact .app (hf ρ) (hx ρ)
  | lam B _ ih => exact .lam B.kinded fun x => ih (HOL.extendBoundEnv x ρ)
  | bool b => exact .boolean b
  | eq x y hx hy =>
      classical
      by_cases h : x.denote (K.restrict S) ρ = y.denote (K.restrict S) ρ
      · simp only [Term.denote, decide_eq_true h]
        exact .eqTrue (Fam.kinded _) (hx ρ) (hy ρ) h
      · simp only [Term.denote, decide_eq_false h]
        exact .eqFalse (Fam.kinded _) (hx ρ) (hy ρ) h
  | choice _ hp => exact .eps (Fam.kinded _) (hp ρ)

end Silmaril.Proofs.Logic.HOL4
