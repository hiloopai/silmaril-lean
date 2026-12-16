module

public import Silmaril.SSA.SSAClosurePaths.Progress.Defs
public import Silmaril.SSA.SSAClosurePaths.Infinite.Thms
import Silmaril.Proofs.SSA.SSAClosurePaths.Progress

/-! # Bounded administrative progress on infinite paths -/

public section

namespace SSA.Closure.Paths.Source

variable {M : Schema} (I : Runtime M) {R : M.T} {Γ : Ctx M.sig}
    (P : Program M Γ R) (γ : I.ctx Γ)

/-- Count every completed effect and jump, including the final jump
to the dispatcher. The bound is uniform in inputs and closure depth. -/
theorem step_bound {a b w} (h : (machine I P γ).Step a w b) :
    2 ≤ w.length + 1 ∧ w.length + 1 ≤ budget P :=
  Proofs.step_bound P γ h

/-- Split at a genuine dynamic call within the syntactic bound. -/
theorem split_bounded {a t} (h : Along ((machine I P γ).run a) t) :
    ∃ b w s, (machine I P γ).Step a w b ∧ 2 ≤ w.length + 1 ∧ w.length + 1 ≤ budget P ∧
      t = Stream'.appendStream' w (Stream'.cons none s) ∧ Along ((machine I P γ).run b) s := by
  obtain ⟨b, w, s, step, eq, tail⟩ := Machine.split_step _ _ _ h
  exact ⟨b, w, s, step, (step_bound I P γ step).1, (step_bound I P γ step).2, eq, tail⟩

end SSA.Closure.Paths.Source
