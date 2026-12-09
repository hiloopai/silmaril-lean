module

public import Silmaril.Computability.Pds.Wire.Defs
public import Silmaril.Computability.Pds.Stage.Thms

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Wire

open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Wire
open Turing

variable {K J : Type} [DecidableEq K] [DecidableEq J] {Γ : K → Type} {Δ : J → Type}
variable {Λ σ : Type}

theorem extStk_update_inl (S : ∀ k, List (Γ k)) (E : ∀ j, List (Δ j)) (k : K)
    (v : List (Γ k)) :
    Function.update (extStk S E) (Sum.inl k) v = extStk (Function.update S k v) E := by
  funext x
  cases x with
  | inl k' =>
    by_cases h : k' = k
    · subst h
      simp only [Function.update_self]
      show v = Function.update S k' v k'
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show S k' = Function.update S k v k'
      rw [Function.update_of_ne h]
  | inr j =>
    rw [Function.update_of_ne (by simp)]
    rfl

theorem extStk_update_inr (S : ∀ k, List (Γ k)) (E : ∀ j, List (Δ j)) (j : J)
    (v : List (Δ j)) :
    Function.update (extStk S E) (Sum.inr j) v = extStk S (Function.update E j v) := by
  funext x
  cases x with
  | inl k =>
    rw [Function.update_of_ne (by simp)]
    rfl
  | inr j' =>
    by_cases h : j' = j
    · subst h
      simp only [Function.update_self]
      show v = Function.update E j' v j'
      rw [Function.update_self]
    · rw [Function.update_of_ne (by simpa using h)]
      show E j' = Function.update E j v j'
      rw [Function.update_of_ne h]

theorem stepAux_extStmt (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (E : ∀ j, List (Δ j)) :
    TM2.stepAux (extStmt Δ q) v (extStk S E) = extCfg E (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    show TM2.stepAux (extStmt Δ q) v
        (Function.update (extStk S E) (Sum.inl k) (f v :: S k)) = _
    rw [extStk_update_inl, ih]
    rfl
  | peek k f q ih =>
    show TM2.stepAux (extStmt Δ q) (f v (S k).head?) (extStk S E) = _
    rw [ih]
    rfl
  | pop k f q ih =>
    show TM2.stepAux (extStmt Δ q) (f v (S k).head?)
        (Function.update (extStk S E) (Sum.inl k) (S k).tail) = _
    rw [extStk_update_inl, ih]
    rfl
  | load a q ih =>
    show TM2.stepAux (extStmt Δ q) (a v) (extStk S E) = _
    rw [ih]
    rfl
  | branch p q₁ q₂ ih₁ ih₂ =>
    show cond (p v) (TM2.stepAux (extStmt Δ q₁) v (extStk S E))
        (TM2.stepAux (extStmt Δ q₂) v (extStk S E)) = _
    rw [ih₁, ih₂]
    show _ = extCfg E (cond (p v) (TM2.stepAux q₁ v S) (TM2.stepAux q₂ v S))
    cases p v <;> rfl
  | goto l => rfl
  | halt => rfl

theorem step_extCfg {M : Λ → TM2.Stmt Γ Λ σ} {M' : Λ → TM2.Stmt (extAlph Γ Δ) Λ σ}
    {l : Λ} (h : M' l = extStmt Δ (M l)) (v : σ) (S : ∀ k, List (Γ k))
    (E : ∀ j, List (Δ j)) :
    TM2.step M' (extCfg E ⟨some l, v, S⟩) = (TM2.step M ⟨some l, v, S⟩).map (extCfg E) := by
  show some (TM2.stepAux (M' l) v (extStk S E)) = some (extCfg E (TM2.stepAux (M l) v S))
  rw [h, stepAux_extStmt]

theorem runSteps_none (M : Λ → TM2.Stmt Γ Λ σ) (k : Nat) (v : σ) (S : ∀ k, List (Γ k)) :
    runSteps M (k + 1) ⟨none, v, S⟩ = none := rfl

theorem runs_running {P : Λ → Prop} {M : Λ → TM2.Stmt Γ Λ σ}
    {M' : Λ → TM2.Stmt (extAlph Γ Δ) Λ σ} (hE : Embeds P M M')
    (hH : ∀ l, ¬ P l → M l = .halt) (E : ∀ j, List (Δ j)) :
    ∀ (k : Nat) (c c' : TM2.Cfg Γ Λ σ), RunsTo M k c c' → c'.l ≠ none →
      RunsTo M' k (extCfg E c) (extCfg E c') := by
  intro k
  induction k with
  | zero =>
    intro c c' h _
    unfold RunsTo runSteps at h
    cases h
    rfl
  | succ k ih =>
    intro c c' h hc'
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none => exact absurd h (by simp [RunsTo, runSteps_none])
    | some l =>
      by_cases hP : P l
      · unfold RunsTo at h ⊢
        rw [runSteps_succ] at h ⊢
        rw [step_extCfg (hE l hP)]
        cases hs : TM2.step M ⟨some l, v, S⟩ with
        | none => rw [hs] at h; cases h
        | some c₁ =>
          rw [hs] at h
          exact ih c₁ c' h hc'
      · exfalso
        unfold RunsTo at h
        rw [runSteps_succ] at h
        have hs : TM2.step M ⟨some l, v, S⟩ = some ⟨none, v, S⟩ := by
          show some (TM2.stepAux (M l) v S) = _
          rw [hH l hP]
          rfl
        rw [hs] at h
        cases k with
        | zero =>
          unfold runSteps at h
          cases h
          exact hc' rfl
        | succ k => exact absurd h (by simp [runSteps_none])

theorem runSteps_self {M : Λ → TM2.Stmt Γ Λ σ} {l : Λ} (h : M l = .goto fun _ => l) (v : σ)
    (S : ∀ k, List (Γ k)) :
    ∀ k, runSteps M k ⟨some l, v, S⟩ = some ⟨some l, v, S⟩ := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [runSteps_succ]
    have hs : TM2.step M ⟨some l, v, S⟩ = some ⟨some l, v, S⟩ := by
      show some (TM2.stepAux (M l) v S) = _
      rw [h]
      rfl
    rw [hs]
    exact ih

theorem runs_halted {P : Λ → Prop} {M : Λ → TM2.Stmt Γ Λ σ}
    {M' : Λ → TM2.Stmt (extAlph Γ Δ) Λ σ} (hE : Embeds P M M')
    (hS : ∀ l, ¬ P l → M l = .goto fun _ => l) (E : ∀ j, List (Δ j)) :
    ∀ (k : Nat) (c c' : TM2.Cfg Γ Λ σ), RunsTo M k c c' → c'.l = none →
      RunsTo M' k (extCfg E c) (extCfg E c') := by
  intro k
  induction k with
  | zero =>
    intro c c' h _
    unfold RunsTo runSteps at h
    cases h
    rfl
  | succ k ih =>
    intro c c' h hc'
    obtain ⟨l, v, S⟩ := c
    cases l with
    | none => exact absurd h (by simp [RunsTo, runSteps_none])
    | some l =>
      by_cases hP : P l
      · unfold RunsTo at h ⊢
        rw [runSteps_succ] at h ⊢
        rw [step_extCfg (hE l hP)]
        cases hs : TM2.step M ⟨some l, v, S⟩ with
        | none => rw [hs] at h; cases h
        | some c₁ =>
          rw [hs] at h
          exact ih c₁ c' h hc'
      · exfalso
        unfold RunsTo at h
        rw [runSteps_self (hS l hP) v S (k + 1)] at h
        cases h
        cases hc'

end Silmaril.Proofs.Computability.Pds.Wire

end
