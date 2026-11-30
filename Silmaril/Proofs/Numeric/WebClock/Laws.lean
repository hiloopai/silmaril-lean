module

public import Silmaril.Numeric.WebClock.Defs
import Silmaril.Numeric.UnixRepresentation.Binary64.Thms
import Silmaril.Numeric.SystemClock.Thms
import Mathlib.Tactic.Linarith

public section

namespace Silmaril.Proofs.Numeric.WebClock

open Silmaril.Numeric
open _root_.Silmaril.Numeric.WebClock _root_.Silmaril.Numeric.SystemClock
open Timestamp UnixRepresentation Ieee754

theorem dateNow_exists_iff (wall : Ticks .utcInstant .millisecond) :
    (∃ value, dateNow wall = .ok value) ↔ wall.ticks.natAbs ≤ 8640000000000000 := by
  unfold dateNow
  split
  next range =>
    refine ⟨fun _ => range, fun _ => ?_⟩
    apply Binary64.encodeExact_of_int (n := wall.ticks)
    · simp [Binary64.count, Ticks.denote, TickUnit.nanosecondsPerTick]
    · omega
  next range => simp [range]

theorem dateNow_roundtrip {wall : Ticks .utcInstant .millisecond} {value : F64}
    (encoded : dateNow wall = .ok value) :
    Binary64.decode .utcInstant value .millisecond .millisecond = .ok wall := by
  unfold dateNow at encoded
  split at encoded
  · exact Binary64.encodeExact_roundtrip encoded
  · cases encoded

theorem floor_coarsening_bounds {isolated : Bool} {clock : SharedClock}
    (grid : Resolution) (minimum : minimumResolution isolated ≤ grid.val) (t : Moment clock) :
    let loss := t.nanos - ((Coarsening.floor grid minimum).apply t).nanos
    0 ≤ loss ∧ loss < grid.val :=
  resolution_floor_bounds grid t.nanos

theorem now_nondecreasing (context : PerformanceContext) (policy : Coarsening context.isolated)
    {a b : Moment context.clock} (ordered : a.nanos ≤ b.nanos) :
    (now context policy a).nanos ≤ (now context policy b).nanos := by
  exact Int.sub_le_sub_right
    (policy.nondecreasing (Int.ediv_le_ediv policy.grid.property ordered)) _

theorem rebase_now (context : PerformanceContext) (policy : Coarsening context.isolated)
    (t : Moment context.clock) :
    rebase? context (now context policy t) =
      some ⟨.estimatedEpoch context.clock context.estimatedEpoch.nanos,
        (policy.apply t).nanos - context.estimatedEpoch.nanos⟩ := by
  unfold rebase?
  rw [ite_eq_left (show (now context policy t).basis =
    .origin context.clock context.global context.timeOrigin.nanos from rfl)]
  have eq : (timeOrigin context).nanos + (now context policy t).nanos =
      (policy.apply t).nanos - context.estimatedEpoch.nanos := by
    simp only [timeOrigin, now]
    omega
  rw [eq]
  rfl

theorem elapsed_now (context : PerformanceContext) (policy : Coarsening context.isolated)
    (a b : Moment context.clock) :
    (now context policy a).delta? (now context policy b) =
      some ((policy.apply b).nanos - (policy.apply a).nanos) := by
  unfold PerformanceReading.delta?
  rw [ite_eq_left (show (now context policy a).basis = (now context policy b).basis from rfl)]
  apply congrArg some
  simp only [now]
  omega

/-- Nearest finite payloads preserve numeric order. Equal inputs use one deterministic encoding. -/
theorem milliseconds_nondecreasing {a b : PerformanceReading} (ordered : a.nanos ≤ b.nanos)
    {pa pb : F64} {qa qb : ℚ}
    (ea : a.toMilliseconds = .ok pa) (eb : b.toMilliseconds = .ok pb)
    (da : pa.toRat? = some qa) (db : pb.toRat? = some qb) : qa ≤ qb := by
  rcases eq_or_lt_of_le ordered with same | lt
  · have e : pa = pb := by
      unfold PerformanceReading.toMilliseconds at ea eb
      rw [same, eb] at ea
      exact (Except.ok.inj ea).symm
    rw [e, db] at da
    exact le_of_eq (Option.some.inj da).symm
  unfold PerformanceReading.toMilliseconds at ea eb
  obtain ⟨x, hx, best₁⟩ := Binary64.encodeRne_nearest ea
  obtain ⟨y, hy, best₂⟩ := Binary64.encodeRne_nearest eb
  rw [da, Option.some.injEq] at hx
  rw [db, Option.some.injEq] at hy
  subst x
  subst y
  let s := Binary64.count (⟨a.nanos⟩ : Ticks .utcInstant .nanosecond) .millisecond
  let t := Binary64.count (⟨b.nanos⟩ : Ticks .utcInstant .nanosecond) .millisecond
  have st : s < t := by
    have hcast : (a.nanos : ℚ) < (b.nanos : ℚ) := by exact_mod_cast lt
    simp only [s, t, Binary64.count, Ticks.denote, TickUnit.nanosecondsPerTick, Int.mul_one]
    exact div_lt_div_of_pos_right hcast (by decide)
  by_contra! reverse
  have h₁ : |s - qa| ≤ |s - qb| := best₁ pb qb db
  have h₂ : |t - qb| ≤ |t - qa| := best₂ pa qa da
  have hleft : qa + qb ≤ 2 * s := by
    by_contra! below
    rw [abs_of_neg (show s - qa < 0 by linarith)] at h₁
    exact (not_lt_of_ge h₁) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hright : 2 * t ≤ qa + qb := by
    by_contra! above
    rw [abs_of_pos (show 0 < t - qb by linarith)] at h₂
    exact (not_lt_of_ge h₂) (abs_lt.mpr ⟨by linarith, by linarith⟩)
  linarith

end Silmaril.Proofs.Numeric.WebClock
