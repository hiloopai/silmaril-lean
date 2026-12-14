module

public import Silmaril.Proofs.Calculi.Forth.Effects.Execution

public section

namespace Silmaril.Calculi.Forth.Effects.Proofs

variable {A N P W : Type} {rules : Rules A N P} {rel : PrimSpec A P W}
variable {c d : Config A N P W} {r : Result A N P W} {n : Nat}

theorem single (h : Step rules rel c r) : Runs rules rel 1 c r := by
  cases r with
  | inl o => exact .halt h
  | inr d => exact .step h .zero

theorem prefixes (h : Diverges rules rel c) (n : Nat) : ∃ d, Runs rules rel n c (.inr d) := by
  obtain ⟨path, rfl, hs⟩ := h
  refine ⟨path n, ?_⟩
  induction n with
  | zero => exact .zero
  | succ n ih => exact append ih (single (hs n))

variable {f : Handler A P W}

theorem pureStep : Step rules (graph f) c r ↔ step rules f c = r :=
  stepIff Support.identity f

theorem pureRun : Within rules (graph f) n c r ↔ run rules f n c = r :=
  runIff Support.identity f

theorem diverges : Diverges rules (graph f) c ↔ ∀ n, ∃ d, run rules f n c = .inr d := by
  constructor
  · intro h n
    obtain ⟨d, hd⟩ := prefixes h n
    exact ⟨d, pureRun.mp hd⟩
  · intro h
    let path n := (run rules f n c).elim (fun _ => c) id
    have live (n : Nat) : run rules f n c = .inr (path n) := by
      obtain ⟨d, hd⟩ := h n
      simp [path, hd]
    refine ⟨path, rfl, fun n => ?_⟩
    have hs : Step rules (graph f) (path n) (step rules f (path n)) := pureStep.mpr rfl
    have hr := append (pureRun.mpr (live n)) (single hs)
    have he : run rules f (n + 1) c = step rules f (path n) := by
      apply pureRun.mp
      cases hx : step rules f (path n) <;> rw [hx] at hr
      · exact ⟨n + 1, .refl, hr⟩
      · exact hr
    exact pureStep.mpr (he.symm.trans (live (n + 1)))

theorem terminalUnique {o t : Reply A W} {m : Nat} (h : Runs rules (graph f) n c (.inl o))
    (g : Runs rules (graph f) m c (.inl t)) : n = m ∧ o = t := by
  induction n generalizing m c with
  | zero => cases h
  | succ n ih =>
    cases h with
    | halt hs =>
      cases g with
      | halt gs => exact ⟨rfl, Sum.inl.inj ((pureStep.mp hs).symm.trans (pureStep.mp gs))⟩
      | step gs _ => cases (pureStep.mp hs).symm.trans (pureStep.mp gs)
    | step hs hr =>
      cases g with
      | halt gs => cases (pureStep.mp hs).symm.trans (pureStep.mp gs)
      | step gs gr =>
        cases Sum.inr.inj ((pureStep.mp hs).symm.trans (pureStep.mp gs))
        obtain ⟨rfl, rfl⟩ := ih hr gr
        exact ⟨rfl, rfl⟩

end Silmaril.Calculi.Forth.Effects.Proofs
