module

public import Silmaril.Logic.Lem.Numeric.Defs
public import Silmaril.Logic.Lem.Core.Thms

/-! # Staged instantiation, admission and preservation of the pointed interpretation -/

public section

namespace Silmaril.Logic.Lem.Numeric

open Core (NumExpr TypeModel TyEnv)

variable {n m k l : Nat}

theorem Constraint.holds_subst (c : Constraint k) (σ : Fin k → NumExpr l) (ν : Assignment l) :
    (c.subst σ).holds ν ↔ c.holds (fun i => (σ i).eval ν) := by
  cases c <;> simp only [subst, holds, NumExpr.eval_subst]

theorem satisfies_subst (cs : List (Constraint k)) (σ : Fin k → NumExpr l) (ν : Assignment l) :
    Satisfies (cs.map (·.subst σ)) ν ↔ Satisfies cs (fun i => (σ i).eval ν) := by
  simp only [Satisfies, List.forall_mem_map, Constraint.holds_subst]

theorem Ty.erase_ofCore (a : Core.Ty m) (τ : Fin m → Ty n k) (ν : Assignment k) :
    (Ty.ofCore τ a).erase ν = a.subst (fun i => (τ i).erase ν) := by
  induction a <;> simp only [ofCore, erase, Core.Ty.specialize, Core.Ty.subst, Core.mappedArgs_eq, NumExpr.eval, *]

theorem Ty.erase_rigid (a : Core.Ty n) (ν : Assignment k) :
    (Ty.ofCore .param a).erase ν = a :=
  (Ty.erase_ofCore a .param ν).trans (Core.Ty.subst_id a)

theorem Ty.erase_subst (a : Ty n k) (τ : Fin n → Ty m l)
    (σ : Fin k → NumExpr l) (ν : Assignment l) :
    (a.subst τ σ).erase ν =
      (a.erase (fun i => (σ i).eval ν)).subst (fun i => (τ i).erase ν) := by
  induction a <;> simp only [erase, subst, Core.Ty.specialize, Core.Ty.subst, NumExpr.eval_subst, Core.mappedArgs_eq, *]

theorem Ty.denote_erase [TypeModel] (a : Ty n k) (ν : Assignment k) (δ : TyEnv n) :
    (a.erase ν).denote δ = a.denote ν δ := by
  induction a <;> simp only [erase, denote, Core.Ty.specialize, Core.Ty.denote, *]

theorem Ty.denote_subst [TypeModel] (a : Ty n k) (τ : Fin n → Ty m l)
    (σ : Fin k → NumExpr l) (ν : Assignment l) (δ : TyEnv m) :
    (a.subst τ σ).denote ν δ =
      a.denote (fun i => (σ i).eval ν) (fun i => (τ i).denote ν δ) := by
  simp only [← denote_erase, erase_subst, Core.Ty.denote_subst]

theorem Scheme.specialize?_iff (s : Scheme n k) (ν : Assignment k) (t : Core.Scheme) :
    s.specialize? ν = some t ↔ Satisfies s.ranges ν ∧ ⟨n, s.body.erase ν⟩ = t := by
  simp [specialize?]

/-- Staging preserves rejection as well as the entire accepted scheme. -/
theorem Scheme.specialize?_subst (s : Scheme n k) (σ : Fin k → NumExpr l) (ν : Assignment l) :
    (s.subst σ).specialize? ν = s.specialize? (fun i => (σ i).eval ν) := by
  simp only [specialize?, subst, satisfies_subst, Ty.erase_subst, Ty.erase, Core.Ty.subst_id]

end Silmaril.Logic.Lem.Numeric
