module

public import Silmaril.Numeric.WebClock.Defs
import Silmaril.Proofs.Numeric.WebClock.Laws

public section

namespace Silmaril.Numeric.WebClock

open Timestamp Ieee754 UnixRepresentation
open SystemClock (Resolution)

theorem dateNow_exists_iff (wall : Ticks .utcInstant .millisecond) :
    (∃ value, dateNow wall = .ok value) ↔ wall.ticks.natAbs ≤ 8640000000000000 :=
  Proofs.Numeric.WebClock.dateNow_exists_iff wall

theorem dateNow_roundtrip {wall : Ticks .utcInstant .millisecond} {value : F64}
    (encoded : dateNow wall = .ok value) :
    Binary64.decode .utcInstant value .millisecond .millisecond = .ok wall :=
  Proofs.Numeric.WebClock.dateNow_roundtrip encoded

theorem floor_coarsening_bounds {isolated : Bool} {clock : SharedClock}
    (grid : Resolution) (minimum : minimumResolution isolated ≤ grid.val) (t : Moment clock) :
    let loss := t.nanos - ((Coarsening.floor grid minimum).apply t).nanos
    0 ≤ loss ∧ loss < grid.val :=
  Proofs.Numeric.WebClock.floor_coarsening_bounds grid minimum t

theorem now_nondecreasing (context : PerformanceContext) (policy : Coarsening context.isolated)
    {a b : Moment context.clock} (ordered : a.nanos ≤ b.nanos) :
    (now context policy a).nanos ≤ (now context policy b).nanos :=
  Proofs.Numeric.WebClock.now_nondecreasing context policy ordered

theorem rebase_now (context : PerformanceContext) (policy : Coarsening context.isolated)
    (t : Moment context.clock) :
    rebase? context (now context policy t) =
      some ⟨.estimatedEpoch context.clock context.estimatedEpoch.nanos,
        (policy.apply t).nanos - context.estimatedEpoch.nanos⟩ :=
  Proofs.Numeric.WebClock.rebase_now context policy t

theorem elapsed_now (context : PerformanceContext) (policy : Coarsening context.isolated)
    (a b : Moment context.clock) :
    (now context policy a).delta? (now context policy b) =
      some ((policy.apply b).nanos - (policy.apply a).nanos) :=
  Proofs.Numeric.WebClock.elapsed_now context policy a b

theorem milliseconds_nondecreasing {a b : PerformanceReading} (ordered : a.nanos ≤ b.nanos)
    {pa pb : F64} {qa qb : ℚ}
    (ea : a.toMilliseconds = .ok pa) (eb : b.toMilliseconds = .ok pb)
    (da : pa.toRat? = some qa) (db : pb.toRat? = some qb) : qa ≤ qb :=
  Proofs.Numeric.WebClock.milliseconds_nondecreasing ordered ea eb da db

theorem PerformanceReading.delta_eq_none_of_ne {start finish : PerformanceReading}
    (h : start.basis ≠ finish.basis) : start.delta? finish = none := by simp [delta?, h]

end Silmaril.Numeric.WebClock
