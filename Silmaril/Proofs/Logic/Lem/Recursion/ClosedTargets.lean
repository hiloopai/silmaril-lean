module

public import Silmaril.Logic.Lem.Recursion.Targets.Closed

public section
namespace Silmaril.Logic.Lem.Recursion.Proofs

open Core HOL4.FromLem
variable {I : TypeModel} {n : Nat} {F : Fragment} {J : Type} {t : J → Ty n}
  (sides : (j : J) → Term F Fin.elim0 (t j) × Term F Fin.elim0 (t j)) (N : Model F)

theorem closedTargets_iff : ClosedTargets sides N ↔ ∀ j δ, (sides j).1.value N δ = (sides j).2.value N δ := by
  constructor
  · intro h j δ
    exact (ToHOL.equation_holds_iff _ _ _).mp (h.1 j) δ (emptyEnv δ)
  · intro h
    have ev (j : J) (δ : TyEnv n) (ρ : Env δ Fin.elim0) :
        (sides j).1.eval N δ ρ = (sides j).2.eval N δ ρ := by
      rw [show ρ = emptyEnv δ from funext fun i => i.elim0]
      exact h j δ
    refine ⟨fun j => (ToHOL.equation_holds_iff _ _ _).mpr (ev j),
      fun j => (ToIsabelle.comparison_iff _ _ N).mpr (ev j), ?_⟩
    intro O H B L sep inj
    obtain ⟨_, st⟩ := HOL4.FromLem.realize_types sep I
    obtain ⟨X, rfl, agree⟩ := HOL4.FromLem.realize st inj N
    refine ⟨X, st, agree, fun j σ => (HOL4.Term.denote_eq_iff _ _ X _).mpr ?_⟩
    have lhs := HOL4.FromLem.closed_agrees st agree σ (sides j).1
    have rhs := HOL4.FromLem.closed_agrees st agree σ (sides j).2
    exact eq_of_heq (lhs.trans ((heq_of_eq (h j _)).trans rhs.symm))

end Silmaril.Logic.Lem.Recursion.Proofs
