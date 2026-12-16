module

public import Silmaril.Proofs.SSA.RAModelBridge.Spin.Simulation

public section

/-! Finite observations and the extra divergence caused by spinning. -/
namespace SSA.RAModelBridge.Spin.Proofs
open Nom
noncomputable section
variable {A X : Type} [DecidableEq A] {w : Word A} {T P : RA.View A}

theorem probe_held (hw : w.state = .held) : ∃ V, w.Probe P T false V (w.hist P) := by
  refine ⟨_, probe_false_iff.mpr ⟨rfl, w.past.tick, lift (w.winner.getD P) w.past.tick, ?_, rfl⟩⟩
  simp [Word.hist, held_winner.mp hw]

theorem probe_exists (w : Word A) (P T : RA.View A) : ∃ b V H, w.Probe P T b V H := by
  cases hs : w.state with
  | free => exact ⟨true, _, _, probe_true_iff.mpr ⟨hs, rfl, rfl⟩⟩
  | held =>
    obtain ⟨V, hv⟩ := probe_held (P := P) (T := T) hs
    exact ⟨false, V, _, hv⟩

variable [Infinite A] [Nominal A X] {c d : State A X} {root ℓ : A} {B : Finset A}

private theorem can_probe :
    (∃ w b V H, c.words.val ℓ = some w ∧ w.Probe P T b V H) ↔ c.pool.lk.val ℓ ≠ none := by
  change _ ↔ (c.words.val ℓ).map Word.state ≠ none
  cases c.words.val ℓ with
  | none => simp
  | some w =>
    obtain ⟨b, V, H, hp⟩ := probe_exists w P T
    exact ⟨fun _ => Option.some_ne_none _, fun _ => ⟨_, b, V, H, rfl, hp⟩⟩

private theorem can_put :
    (∃ w V H, c.words.val ℓ = some w ∧ w.Put P T V H) ↔ c.pool.lk.val ℓ = some .held := by
  rw [word_iff (ws := c.words) rfl]
  constructor
  · rintro ⟨_, _, _, he, hp⟩; exact ⟨_, he, (put_iff.mp hp).1⟩
  · rintro ⟨_, he, h⟩; exact ⟨_, _, _, he, put_iff.mpr ⟨h, 0, rfl, rfl⟩⟩

private theorem can_destroy :
    (∃ w, c.words.val ℓ = some w ∧ w.winner = none) ↔ c.pool.lk.val ℓ = some .free := by
  rw [word_iff (ws := c.words) rfl]
  simp only [free_winner]

theorem fault_iff : Fault root c ↔ RAModelBridge.Fault root c.decode := by
  constructor
  · intro hf
    cases hf with
    | base ht h => exact .inl (.base ht h)
    | read ht h => exact .inr ⟨_, _, _, ht, h⟩
    | join ht h => exact .inl (.join ht h)
    | detach ht h => exact .inl (.detach ht h)
    | acquire ht h => exact .inl (.acquire ht (not_not.mp (mt can_probe.mpr h)))
    | release ht h => exact .inl (.release ht (mt can_put.mpr h))
    | destroy ht h => exact .inl (.destroy ht (mt can_destroy.mpr h))
  · rintro (hf | ⟨_, _, _, ht, h⟩)
    · cases hf with
      | base ht h => exact .base ht h
      | join ht h => exact .join ht h
      | detach ht h => exact .detach ht h
      | acquire ht h => exact .acquire ht (fun he => can_probe.mp he h)
      | release ht h => exact .release ht (mt can_put.mp h)
      | destroy ht h => exact .destroy ht (mt can_destroy.mp h)
    · exact .read ht h

theorem faults_iff : Faults root c ↔ RAModelBridge.Faults root c.decode := by
  constructor
  · rintro ⟨_, _, hr, hf⟩
    exact ⟨_, _, run_project hr, fault_iff.mp hf⟩
  · rintro ⟨_, _, hr, hf⟩
    obtain ⟨d, hrun, rfl⟩ := run_iff.mpr hr
    exact ⟨_, d, hrun, fault_iff.mpr hf⟩

/-- A reachable retry alone suffices for unfair divergence. -/
theorem spin_diverges (hr : Run root c B d) (hf : Retry root d) : Diverges root c := by
  refine ⟨fun e => ∃ B, Run root e B d, ⟨B, hr⟩, ?_⟩
  rintro e ⟨_, h⟩
  cases h with
  | refl => exact .inr ⟨∅, d, .inr ⟨rfl, rfl, hf⟩, _, .refl _⟩
  | step hs h => exact .inr ⟨_, _, hs, _, h⟩

theorem diverges_realize (hd : RAModelBridge.Diverges root c.decode) : Diverges root c := by
  obtain ⟨I, hi, hn⟩ := hd
  refine ⟨fun e => I e.decode, hi, fun e he => ?_⟩
  rcases hn e.decode he with ht | ⟨_, _, hs, hi'⟩
  · exact .inl ht
  · obtain ⟨d, ha, rfl⟩ := advance_realize hs
    exact .inr ⟨_, d, .inl ha, hi'⟩

theorem append_turn {e : State A X} {D : Finset A}
    (hr : Run root c B d) (hs : Step root d D e) : ∃ B', Run root c B' e := by
  induction hr with
  | refl => exact ⟨_, .step hs (.refl _)⟩
  | step ht _ ih =>
    obtain ⟨_, he⟩ := ih hs
    exact ⟨_, .step ht he⟩

theorem diverges_iff :
    Diverges root c ↔ RAModelBridge.Diverges root c.decode ∨ ∃ B d, Run root c B d ∧ Retry root d := by
  constructor
  · rintro ⟨I, hi, hn⟩
    by_cases hf : ∃ B d, Run root c B d ∧ Retry root d
    · exact .inr hf
    left
    refine ⟨fun b => ∃ B d, Run root c B d ∧ d.decode = b ∧ I d, ⟨_, c, .refl _, rfl, hi⟩, ?_⟩
    rintro _ ⟨_, d, hr, rfl, hi'⟩
    rcases hn d hi' with ht | ⟨_, _, hs, hi''⟩
    · exact .inl ht
    obtain ⟨_, he⟩ := append_turn hr hs
    rcases hs with ha | ⟨_, _, h⟩
    · exact .inr ⟨_, _, advance_project ha, _, _, he, rfl, hi''⟩
    · exact (hf ⟨_, d, hr, h⟩).elim
  · rintro (hd | ⟨_, _, hr, hf⟩)
    · exact diverges_realize hd
    · exact spin_diverges hr hf

end
end SSA.RAModelBridge.Spin.Proofs
