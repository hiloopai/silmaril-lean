module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Infinite
public import Silmaril.Proofs.SSA.SSAClosurePaths.Events
public import Silmaril.SSA.SSAClosurePaths.Source.Thms
public import Silmaril.SSA.SSAClosurePaths.Progress.Thms

/-! Lift an exact call sequence and its ordered logs, or recover them from the jump stream. -/

public section

namespace SSA.Closure.Paths.Proofs

open Source

variable {M : Schema} {Γ : Ctx M.sig} {R : M.T} (I : Runtime M) (P : Program M Γ R) (γ : I.ctx Γ)

theorem observed_eval (b : Body M R Γ) (v : Outcome I R) :
    (∃ es, observed I b γ es v) ↔ v ∈ b.eval I γ := by
  rw [← Source.body_exec]
  constructor
  · rintro ⟨es, h⟩
    obtain ⟨w, he, _⟩ := (body_logs es b γ v).mpr h
    exact ⟨w, he⟩
  · rintro ⟨w, he⟩
    exact ⟨_, (body_logs _ b γ v).mp ⟨w, he, rfl⟩⟩

theorem path_segments (t : Tape I) :
    (machine I P γ).Path none t ↔ ∃ x es, Calls I P γ x es ∧ Segments I P γ t x es := by
  constructor
  · rintro ⟨x, s, hx, hs, h⟩
    choose w hw he using h
    refine ⟨x, fun n => (w n).filterMap id, ⟨hx, fun n => ?_⟩, s, hs, fun n => ?_⟩
    · exact (step_logs _ P γ _ _).mp ⟨w n, hw n, rfl⟩
    · obtain ⟨lo, hi⟩ := Source.step_bound I P γ (hw n)
      exact ⟨w n, hw n, rfl, lo, hi, he n⟩
  · rintro ⟨x, _, ⟨hx, _⟩, s, hs, h⟩
    refine ⟨x, s, hx, hs, fun n => ?_⟩
    obtain ⟨w, hw, _, _, _, he⟩ := h n
    exact ⟨w, hw, he⟩

theorem lift_calls {x es} (h : Calls I P γ x es) : ∃ t, Segments I P γ t x es := by
  have step n := (step_logs _ P γ _ _).mpr (h.2 n)
  choose w hw hl using step
  obtain ⟨s, hs⟩ := stitch w
  refine ⟨s 0, s, rfl, fun n => ?_⟩
  obtain ⟨lo, hi⟩ := Source.step_bound I P γ (hw n)
  exact ⟨w n, hw n, hl n, lo, hi, hs n⟩

end SSA.Closure.Paths.Proofs
