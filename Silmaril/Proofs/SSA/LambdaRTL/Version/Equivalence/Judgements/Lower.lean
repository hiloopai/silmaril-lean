module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Judgements.Defs

public section

namespace Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Judgements

open Silmaril.SSA.LambdaRTL Silmaril.SSA.LambdaRTL.Institution
open Silmaril.SSA.LambdaRTL.Version.Equivalence.Judgements

variable {V W L F G : Type} [DecidableEq V]

private theorem vars_map (h : F → G) (r : Region V L F) : (r.mapOp h).vars = r.vars := by
  have op (o : Op V F) : (o.mapOp h).fv = o.fv := by cases o <;> rfl
  induction r <;> simp only [Region.vars, Region.mapOp, *]

omit [DecidableEq V] in
private theorem rename_map (h : F → G) (f : V → W) (r : Region V L F) :
    (r.mapOp h).rename f = (r.rename f).mapOp h := by
  have op (o : Op V F) : (o.mapOp h).rename f = (o.rename f).mapOp h := by cases o <;> rfl
  induction r <;> simp only [Region.rename, Region.mapOp, *]

theorem lower_map [Infinite V] (h : F → G) (j : SSAJudgement (V × ℕ) L F) :
    lower (j.map h) = (lower j).map h := by
  simp only [lower, support, SSAJudgement.map, Judgement.map, vars_map, rename_map]

variable [DecidableEq L] [Infinite V] {M : Type → Type} [Monad M] [LawfulMonad M] {α : Type}

theorem lower_sat (R : M (L × α) → M (L × α) → Prop) (m : Model F M α)
    (j : SSAJudgement (V × ℕ) L F) :
    (∀ σ, R ((lower j).lhs.evalObs m σ) ((lower j).rhs.evalObs m σ)) ↔
      ∀ ρ, R (j.lhs.evalSSA m ρ) (j.rhs.evalSSA m ρ) := by
  classical
  let f := RoundTrip.deversion (support j)
  have inj := deversion_injOn (support j)
  have same (σ : V → α) (ρ : V × ℕ → α) (h : ∀ p ∈ support j, σ (f p) = ρ p) :
      R ((lower j).lhs.evalObs m σ) ((lower j).rhs.evalObs m σ) ↔
        R (j.lhs.evalSSA m ρ) (j.rhs.evalSSA m ρ) := by
    unfold lower
    rw [Region.evalObs_rename_on m inj j.lhs (fun p hp => by simp [support, hp]) h,
      Region.evalObs_rename_on m inj j.rhs (fun p hp => by simp [support, hp]) h,
      Region.evalObs_eq_evalSSA_of_isSSA m j.lhs_ssa, Region.evalObs_eq_evalSSA_of_isSSA m j.rhs_ssa]
  constructor
  · intro H ρ
    let σ (x : V) := if a : ∃ p ∈ support j, f p = x then ρ a.choose else m.unit
    apply (same σ ρ ?_).mp (H σ)
    intro p hp
    have a : ∃ q ∈ support j, f q = f p := ⟨p, hp, rfl⟩
    simp only [σ, dite_eq_left a, inj a.choose_spec.1 hp a.choose_spec.2]
  · intro H σ
    exact (same σ (σ ∘ f) (fun _ _ => rfl)).mpr (H _)

end Silmaril.Proofs.SSA.LambdaRTL.Version.Equivalence.Judgements
