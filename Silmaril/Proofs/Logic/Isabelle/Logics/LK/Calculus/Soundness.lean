module

public import Silmaril.Logic.Isabelle.Logics.LK.Calculus.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK

open Silmaril.Logic.Isabelle.Logics
open LK0.FirstOrder (Fact claim seq)

theorem sound_descriptions : LK.system.LocallySound LK0.FirstOrder.valid := by
  intro M r ps c hs hp
  cases hs
  case base h => exact LK0.FirstOrder.sound_descriptions M _ _ _ h hp
  all_goals
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, LK0.FirstOrder.valid, seq, claim] at hp ⊢
    intro ρ hg
  case monotonic γ h p q =>
    intro hh
    have ha : LK0.Holds (LK0.Expr.interpret M ρ) (h, [p]) :=
      fun _ => ⟨p, by simp, hh p (by simp)⟩
    exact hp ρ ⟨ha, hg⟩ (fun a hm => hh a (List.mem_append_left _ hm))
  case leftCong γ p p' h f h' f' =>
    have h₁ := hp.1 ρ hg
    have h₂ : LK0.Expr.interpret M ρ p' →
        LK0.Holds (LK0.Expr.interpret M ρ) (h, f) = LK0.Holds (LK0.Expr.interpret M ρ) (h', f') :=
      fun ht => hp.2 ρ ⟨fun _ => ⟨p', by simp, ht⟩, hg⟩
    simp only [Fact.interpret, LK0.Holds, List.forall_mem_cons] at h₁ h₂ ⊢
    rw [h₁]
    by_cases ht : LK0.Expr.interpret M ρ p'
    · simpa [ht] using h₂ ht
    · simp [ht]

end Silmaril.Proofs.Logic.Isabelle.Logics.LK
