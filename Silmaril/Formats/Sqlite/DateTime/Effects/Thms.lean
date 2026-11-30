module

public import Silmaril.Formats.Sqlite.DateTime.Effects.Defs
public import Silmaril.Formats.Sqlite.DateTime.Effects.Interaction.Thms
import Silmaril.Proofs.Formats.Sqlite.DateTime.Effects.Laws

/-! Checked clock and localtime branches, UTC correction and probe bounds. -/

public section

namespace Silmaril.Formats.Sqlite.DateTime.Effects

open Interaction

theorem direct_range_time_t (jd : IJD) (h : directRange jd = true) :
    0 ≤ localtimeSecond jd ∧ localtimeSecond jd ≤ 2147385600 :=
  Proofs.Formats.Sqlite.DateTime.Effects.direct_range_time_t jd h

theorem direct_range_unix_iff (ticks : Int) :
    directRange (unixEpoch + ticks) = true ↔ 0 ≤ ticks ∧ ticks ≤ 2147385600000 :=
  Proofs.Formats.Sqlite.DateTime.Effects.direct_range_unix_iff ticks

theorem localtime_second_unix (ticks : Int) (h : 0 ≤ ticks) :
    localtimeSecond (unixEpoch + ticks) = ticks / 1000 :=
  Proofs.Formats.Sqlite.DateTime.Effects.localtime_second_unix ticks h

theorem equivalent_year_bounds (year : Int) :
    1997 ≤ equivalentYear year ∧ equivalentYear year ≤ 2003 :=
  Proofs.Formats.Sqlite.DateTime.Effects.equivalent_year_bounds year

theorem zone_omitted (profile : LocaltimeProfile) (h : profile.build = .omitted)
    (purity : Purity) (name : String) (modifier : ZoneModifier) (state : DateState) :
    zoneStep profile purity name modifier state = .done .reject :=
  Proofs.Formats.Sqlite.DateTime.Effects.zone_omitted profile h purity name modifier state

theorem zone_denied (profile : LocaltimeProfile) (enabled : profile.build ≠ .omitted)
    (purity : Purity) (name : String) (err : SqlError) (denied : purity.check name = some err)
    (modifier : ZoneModifier) (state : DateState) :
    zoneStep profile purity name modifier state = .done (.error err) :=
  Proofs.Formats.Sqlite.DateTime.Effects.zone_denied profile enabled purity name err denied modifier state

theorem utc_noop (profile : LocaltimeProfile) (enabled : profile.build ≠ .omitted)
    (name : String) (state : DateState) (h : state.isUtc = true) :
    zoneStep profile .ordinary name .utc state = .done (.next state) :=
  Proofs.Formats.Sqlite.DateTime.Effects.utc_noop profile enabled name state h

theorem localtime_noop (profile : LocaltimeProfile) (enabled : profile.build ≠ .omitted)
    (name : String) (state : DateState) (h : state.isLocal = true) :
    zoneStep profile .ordinary name .localtime state = .done (.next { state with isUtc := false }) :=
  Proofs.Formats.Sqlite.DateTime.Effects.localtime_noop profile enabled name state h

theorem clock_cached (vfs : VfsClock) (cache : ClockCache) (h : cache.reading ≠ 0) :
    readClock vfs .statement cache = .done (cache.reading, cache) :=
  Proofs.Formats.Sqlite.DateTime.Effects.clock_cached vfs cache h

theorem clock_first_int64 (vfs : VfsClock) (h : vfs.usesInt64 = true) :
    readClock vfs .statement .beginStep = .ask .currentTimeInt64 (fun
      | .ok value => .done (value.toInt, ⟨value.toInt⟩)
      | .error .. => .done (0, .beginStep)) :=
  Proofs.Formats.Sqlite.DateTime.Effects.clock_first_int64 vfs h

theorem clock_first_legacy (vfs : VfsClock) (h : vfs.usesInt64 = false) :
    readClock vfs .statement .beginStep = .ask .currentTime (fun
      | .ok day => .done (legacyMilliseconds day, ⟨legacyMilliseconds day⟩)
      | .error .. => .done (0, .beginStep)) :=
  Proofs.Formats.Sqlite.DateTime.Effects.clock_first_legacy vfs h

theorem clock_negative_reject (vfs : VfsClock) (cache : ClockCache) (h : cache.reading < 0)
    (name : String) (state : DateState) :
    setCurrent .ordinary name vfs .statement cache state = .done (.reject, cache) :=
  Proofs.Formats.Sqlite.DateTime.Effects.clock_negative_reject vfs cache h name state

theorem localtime_input_direct (state : DateState) (jd : IJD) (h : state.iJD = some jd)
    (direct : directRange jd = true) :
    localtimeInput state = ⟨localtimeSecond jd, 0⟩ :=
  Proofs.Formats.Sqlite.DateTime.Effects.localtime_input_direct state jd h direct

theorem utcSearch_bound (profile : LocaltimeProfile) (original guess : IJD) (remaining : Nat) :
    Bounded (localtimeProbeWeight profile) (remaining + 1)
      (utcSearch profile original remaining guess) :=
  Proofs.Formats.Sqlite.DateTime.Effects.utcSearch_bound profile original guess remaining

theorem utc_trace_calls {σ : Type} {allows : Allows σ} (profile : LocaltimeProfile)
    (original : IJD) {before after : σ} {trace : List Event} {result : Except SqlError IJD}
    (h : Runs allows (utcSearch profile original 3 original) before trace result after) :
    trace.length ≤ 8 :=
  Proofs.Formats.Sqlite.DateTime.Effects.utc_trace_calls profile original h

theorem utcSearch_failure {σ : Type} {allows : Allows σ} (profile : LocaltimeProfile)
    (original guess : IJD) (remaining : Nat) {before after : σ} {trace : List Event} {err : SqlError}
    (h : Runs allows (toLocaltime profile {iJD := some guess}) before trace (.error err) after) :
    Runs allows (utcSearch profile original remaining guess) before trace (.error err) after :=
  Proofs.Formats.Sqlite.DateTime.Effects.utcSearch_failure profile original guess remaining h

theorem utcSearch_last {σ : Type} {allows : Allows σ} (profile : LocaltimeProfile)
    (original guess : IJD) {before after : σ} {trace : List Event} {localState : DateState}
    (h : Runs allows (toLocaltime profile {iJD := some guess}) before trace (.ok localState) after) :
    Runs allows (utcSearch profile original 0 guess) before trace (.ok guess) after :=
  Proofs.Formats.Sqlite.DateTime.Effects.utcSearch_last profile original guess h

theorem utcSearch_converged {σ : Type} {allows : Allows σ} (profile : LocaltimeProfile)
    (original guess : IJD) (remaining : Nat) {before after : σ} {trace : List Event}
    {localState : DateState}
    (h : Runs allows (toLocaltime profile {iJD := some guess}) before trace (.ok localState) after)
    (fixed : Internal.sourceIJD (Internal.computeJD localState) = original) :
    Runs allows (utcSearch profile original remaining guess) before trace (.ok guess) after :=
  Proofs.Formats.Sqlite.DateTime.Effects.utcSearch_converged profile original guess remaining h fixed

theorem utcSearch_retry {σ : Type} {allows : Allows σ} (profile : LocaltimeProfile)
    (original guess : IJD) (remaining : Nat) {before mid after : σ}
    {left right : List Event} {localState : DateState} {result : Except SqlError IJD}
    (h : Runs allows (toLocaltime profile {iJD := some guess}) before left (.ok localState) mid)
    (different : Internal.sourceIJD (Internal.computeJD localState) ≠ original)
    (rest : Runs allows (utcSearch profile original remaining
      (guess - (Internal.sourceIJD (Internal.computeJD localState) - original)))
      mid right result after) :
    Runs allows (utcSearch profile original (remaining + 1) guess) before (left ++ right)
      result after :=
  Proofs.Formats.Sqlite.DateTime.Effects.utcSearch_retry profile original guess remaining h different rest

theorem utcSearch_constant_offset {σ : Type} {allows : Allows σ}
    (profile : LocaltimeProfile) (original offset : IJD) (remaining : Nat)
    {before mid after : σ} {left right : List Event} {first second : DateState}
    (nonzero : offset ≠ 0)
    (firstRun : Runs allows (toLocaltime profile {iJD := some original}) before left (.ok first) mid)
    (firstValue : Internal.sourceIJD (Internal.computeJD first) = original + offset)
    (secondRun : Runs allows (toLocaltime profile {iJD := some (original - offset)})
      mid right (.ok second) after)
    (secondValue : Internal.sourceIJD (Internal.computeJD second) = original - offset + offset) :
    Runs allows (utcSearch profile original (remaining + 1) original) before (left ++ right)
      (.ok (original - offset)) after :=
  Proofs.Formats.Sqlite.DateTime.Effects.utcSearch_constant_offset profile original offset remaining nonzero firstRun firstValue secondRun secondValue

theorem utc_trace_probes {σ : Type} {allows : Allows σ} (profile : LocaltimeProfile)
    (original : IJD) {before after : σ} {trace : List Event} {result : Except SqlError IJD}
    (h : Runs allows (utcSearch profile original 3 original) before trace result after) :
    (trace.map fun event => localtimeProbeWeight profile event.request).sum ≤ 4 :=
  Proofs.Formats.Sqlite.DateTime.Effects.utc_trace_probes profile original h

end Silmaril.Formats.Sqlite.DateTime.Effects
