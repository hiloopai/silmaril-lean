module

public import Silmaril.Calculi.Forth.Thms
public import Silmaril.Proofs.Calculi.Forth.Effects.Determinism

public section

namespace Silmaril.Calculi.Forth.Effects.Proofs

variable {A N P W : Type} (M : Machine A N P) (c : Config A N P W)

theorem liftStep :
    let r := step (.ofMachine M) (pureHandler M) c
    r.move = M.step c.state ∧ r.world = c.world := by
  rcases c with ⟨⟨ws, s, ks⟩, w⟩
  cases ws with
  | nil => cases ks <;> exact ⟨rfl, rfl⟩
  | cons x ws =>
    cases x with
    | lit _ => exact ⟨rfl, rfl⟩
    | branch _ _ => cases s <;> exact ⟨rfl, rfl⟩
    | call n =>
      cases hd : M.dict n <;>
        simp only [step, stepM, dispatch, Rules.ofMachine, hd, Machine.step] <;> exact ⟨rfl, rfl⟩
    | prim p =>
      cases hp : M.applyPrim p s <;>
        simp only [step, stepM, dispatch, Config.store, pureHandler, hp, Machine.step] <;>
        exact ⟨rfl, rfl⟩

theorem liftRun (n : Nat) :
    let r := run (.ofMachine M) (pureHandler M) n c
    r.observe = M.run n c.state ∧ r.world = c.world := by
  induction n generalizing c with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hm, hw⟩ := liftStep M c
    rw [Machine.run, ← hm]
    simp only [step, run, runM] at hw ⊢
    cases hs : stepM (.ofMachine M) (pureHandler M) c with
    | inl o => rw [hs] at hw; exact ⟨rfl, hw⟩
    | inr d =>
      rw [hs] at hw
      obtain ⟨ho, hw'⟩ := ih d
      exact ⟨ho, hw'.trans hw⟩

theorem liftEval (o : Outcome A) :
    Eval M c.state o ↔ ∃ t, Exec (.ofMachine M) (graph (pureHandler M)) c t ∧ t.outcome = o := by
  constructor
  · intro e
    obtain ⟨n, hn⟩ := eval_iff_run.mp e
    have ho := (liftRun M c n).1.trans hn
    cases hr : run (.ofMachine M) (pureHandler M) n c with
    | inr _ => simp [hr, Result.observe] at ho
    | inl t =>
      obtain ⟨k, _, hk⟩ := pureRun.mpr hr
      exact ⟨t, ⟨k, hk⟩, by simpa [hr, Result.observe] using ho⟩
  · rintro ⟨t, ⟨n, hn⟩, rfl⟩
    have he : run (.ofMachine M) (pureHandler M) n c = .inl t := pureRun.mp ⟨n, .refl, hn⟩
    exact run_sound (n := n) (by rw [← (liftRun M c n).1, he]; rfl)

theorem liftDiverges :
    Diverges (.ofMachine M) (graph (pureHandler M)) c ↔ ∀ n, M.run n c.state = none := by
  rw [diverges]
  apply forall_congr'
  intro n
  rw [← (liftRun M c n).1]
  cases run (.ofMachine M) (pureHandler M) n c <;> simp [Result.observe]

end Silmaril.Calculi.Forth.Effects.Proofs
