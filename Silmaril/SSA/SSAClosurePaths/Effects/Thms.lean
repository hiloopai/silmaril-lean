module

public import Silmaril.SSA.SSAClosurePaths.Effects.Defs
import Silmaril.Proofs.SSA.SSAClosurePaths.Alignment
import Silmaril.Proofs.SSA.SSAClosurePaths.Cuts

/-! # Direct CPS logs and their segmentation into scheduled actions -/

public section

namespace SSA.Closure.Paths.Source

variable {M : Schema} (I : Runtime M) {Γ : Ctx M.sig} {R : M.T}

theorem observed_eval (b : Body M R Γ) (γ : I.ctx Γ) (v : Outcome I R) :
    (∃ es, observed I b γ es v) ↔ v ∈ b.eval I γ :=
  Proofs.observed_eval I γ b v

theorem body_logs (b : Body M R Γ) (γ : I.ctx Γ) (es : List (Event I)) (v : Outcome I R) :
    (∃ w, (body I b γ).Exec w v ∧ w.filterMap id = es) ↔ observed I b γ es v :=
  Proofs.body_logs es b γ v

variable (P : Program M Γ R) (γ : I.ctx Γ)

theorem step_logs (x y : Option (Call M I.ground)) (es : List (Event I)) :
    (∃ w, (machine I P γ).Step x w y ∧ w.filterMap id = es) ↔
      ∃ c, y = some c ∧ observedAt I P γ x es (.inr c) :=
  Proofs.step_logs es P γ x y

theorem path_segments (t : Tape I) :
    (machine I P γ).Path none t ↔ ∃ x es, Calls I P γ x es ∧ Segments I P γ t x es :=
  Proofs.path_segments I P γ t

theorem lift_calls {x es} (h : Calls I P γ x es) : ∃ t, Segments I P γ t x es :=
  Proofs.lift_calls I P γ h

/-- Cofinal positions on the same tape. The observed history there
is the concatenation of the logs of the first n source activations. -/
theorem history_cuts {t x es} (h : Segments I P γ t x es) :
    ∃ c : Nat → Nat, c 0 = 0 ∧ ∀ n, c n + 2 ≤ c (n+1) ∧ c (n+1) ≤ c n + budget P ∧
      2*n ≤ c n ∧ c n ≤ n * budget P ∧ history t (c n) = (List.range n).flatMap es :=
  Proofs.history_cuts I P γ h

end SSA.Closure.Paths.Source
