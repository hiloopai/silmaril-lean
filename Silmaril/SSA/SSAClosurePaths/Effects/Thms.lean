module

public import Silmaril.SSA.SSAClosurePaths.Effects.Defs
import Silmaril.Proofs.SSA.SSAClosurePaths.Alignment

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

end SSA.Closure.Paths.Source
