module

public import Silmaril.Numeric.Duration.Calendar.Defs
import Silmaril.Proofs.Numeric.Duration.Calendar

public section

namespace Silmaril.Numeric.Duration.Calendar

open TimeZone

namespace Delta

@[simp] theorem shiftWall_days (days : Int) (policy : MonthEnd) (wall : WallTime) :
    (⟨0, days⟩ : Delta).shiftWall? policy wall =
      some ⟨wall.ticks + days * nanosecondsPerDay⟩ := by
  simp [shiftWall?]

/-- The anchor and shifted wall reading determine the inputs to the resolver. -/
theorem apply_eq_some_iff {duration : Delta} {rules : Rules} {policy : Policy}
    {anchor target : UnixTime} :
    duration.apply? rules policy anchor = some target ↔
      ∃ startWall stopWall, rules.toLocal? anchor = some startWall ∧
        duration.shiftWall? policy.monthEnd startWall = some stopWall ∧
        rules.resolve? stopWall policy.resolve = some target :=
  Proofs.Numeric.Duration.Calendar.apply_eq_some_iff

/-- Evaluation uses two supported nominal endpoints, even for a finite schedule. -/
theorem supports_of_apply {duration : Delta} {rules : Rules} {policy : Policy}
    {anchor target : UnixTime} (h : duration.apply? rules policy anchor = some target) :
    rules.Supports anchor ∧ rules.Supports target :=
  Proofs.Numeric.Duration.Calendar.supports_of_apply h

/-- The nominal Unix elapsed time differs from the anchored wall displacement
    by at most the width of the supplied offset range. -/
theorem elapsed_bounds {rules : Rules} {policy : ResolvePolicy} {anchor target : UnixTime}
    {startWall stopWall : WallTime} {lo hi : Int} (bounded : rules.OffsetsWithin lo hi)
    (start : rules.toLocal? anchor = some startWall)
    (stop : rules.resolve? stopWall policy = some target) :
    stopWall.ticks - startWall.ticks - (hi - lo) ≤ target.ticks - anchor.ticks ∧
      target.ticks - anchor.ticks ≤ stopWall.ticks - startWall.ticks + (hi - lo) :=
  Proofs.Numeric.Duration.Calendar.elapsed_bounds bounded start stop

end Delta

end Silmaril.Numeric.Duration.Calendar
