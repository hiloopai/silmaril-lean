module

public import Silmaril.Logic.Isabelle.Logics.CCL.Evaluation.Defs

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Evaluation

open Silmaril.Logic.Isabelle.Logics.CCL

theorem sound {n t v} (h : eval? n t = some v) : Eval t v := by
  induction n generalizing t v with
  | zero => cases h
  | succ n ih =>
    cases t with
    | bit | pair | lam => cases h; constructor
    | app f x =>
      simp only [eval?] at h
      split at h
      · rename_i b c he
        exact .app (ih he) (ih h)
      · cases h
    | cases t d e p l c =>
      simp only [eval?] at h
      split at h
      · rename_i w he
        exact .cases (ih he) (ih h)
      · cases h

theorem complete {t v} (h : Eval t v) : ∃ N, ∀ n ≥ N, eval? n t = some v := by
  induction h with
  | bit | pair | lam => exact ⟨1, fun n h => by cases n with | zero => omega | succ => rfl⟩
  | app _ _ ih ih' | cases _ _ ih ih' =>
    obtain ⟨j, a⟩ := ih
    obtain ⟨k, b⟩ := ih'
    refine ⟨max j k + 1, ?_⟩
    intro n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [eval?, a n (by omega)]
      exact b n (by omega)

end Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Evaluation
