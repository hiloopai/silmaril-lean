module

public import Silmaril.Numeric.Duration.Calendar.Defs
import Silmaril.Numeric.TimeZone.Thms

public section

namespace Silmaril.Proofs.Numeric.Duration.Calendar

open Silmaril.Numeric.Duration.Calendar
open Silmaril.Numeric.TimeZone

theorem apply_eq_some_iff {duration : Delta} {rules : Rules} {policy : Policy}
    {anchor target : UnixTime} :
    duration.apply? rules policy anchor = some target ↔
      ∃ startWall stopWall, rules.toLocal? anchor = some startWall ∧
        duration.shiftWall? policy.monthEnd startWall = some stopWall ∧
        rules.resolve? stopWall policy.resolve = some target := by
  change ((rules.toLocal? anchor).bind fun wall =>
    (duration.shiftWall? policy.monthEnd wall).bind fun shifted =>
      rules.resolve? shifted policy.resolve) = some target ↔ _
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨startWall, start, stopWall, shift, resolve⟩
    exact ⟨startWall, stopWall, start, shift, resolve⟩
  · rintro ⟨startWall, stopWall, start, shift, resolve⟩
    exact ⟨startWall, start, stopWall, shift, resolve⟩

private theorem matches_of_resolve {rules : Rules} {policy : ResolvePolicy} {wall : WallTime}
    {time : UnixTime} (h : rules.resolve? wall policy = some time) : rules.Matches wall time := by
  cases policy
  · exact (Rules.resolveUnique_eq_some_iff.mp h).1
  · exact (Rules.resolveEarliest_spec h).1
  · exact (Rules.resolveLatest_spec h).1

private theorem supports_of_local {rules : Rules} {time : UnixTime} {wall : WallTime}
    (h : rules.toLocal? time = some wall) : rules.Supports time :=
  Rules.toLocal_isSome_iff.mp (by rw [h]; rfl)

theorem supports_of_apply {duration : Delta} {rules : Rules} {policy : Policy}
    {anchor target : UnixTime} (h : duration.apply? rules policy anchor = some target) :
    rules.Supports anchor ∧ rules.Supports target := by
  obtain ⟨_, _, start, _, resolve⟩ := apply_eq_some_iff.mp h
  exact ⟨supports_of_local start, supports_of_local (matches_of_resolve resolve)⟩

private theorem offset_bound {rules : Rules} {time : UnixTime} {offset : Offset} {lo hi : Int}
    (bounded : rules.OffsetsWithin lo hi) (actual : rules.offsetAt? time = some offset) :
    lo ≤ offset.nanoseconds ∧ offset.nanoseconds ≤ hi := by
  cases rules with
  | fixed fixed =>
    cases Option.some.inj actual
    exact bounded
  | scheduled schedule =>
    obtain ⟨segment, member, _, rfl⟩ := Schedule.offsetAt_eq_some_iff.mp actual
    exact bounded segment member

private theorem wall_offset {rules : Rules} {time : UnixTime} {wall : WallTime} {lo hi : Int}
    (bounded : rules.OffsetsWithin lo hi) (actual : rules.toLocal? time = some wall) :
    lo ≤ wall.ticks - time.ticks ∧ wall.ticks - time.ticks ≤ hi := by
  obtain ⟨offset, hOffset, rfl⟩ := Option.map_eq_some_iff.mp actual
  have limits := offset_bound bounded hOffset
  simp only [Offset.toLocal]
  omega

theorem elapsed_bounds {rules : Rules} {policy : ResolvePolicy} {anchor target : UnixTime}
    {startWall stopWall : WallTime} {lo hi : Int} (bounded : rules.OffsetsWithin lo hi)
    (start : rules.toLocal? anchor = some startWall)
    (stop : rules.resolve? stopWall policy = some target) :
    stopWall.ticks - startWall.ticks - (hi - lo) ≤ target.ticks - anchor.ticks ∧
      target.ticks - anchor.ticks ≤ stopWall.ticks - startWall.ticks + (hi - lo) := by
  have startBound := wall_offset bounded start
  have stopBound := wall_offset bounded (matches_of_resolve stop)
  omega

end Silmaril.Proofs.Numeric.Duration.Calendar
