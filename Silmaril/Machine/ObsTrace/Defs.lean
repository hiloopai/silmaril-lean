module

/-! # ObsTrace: shared finite/infinite observation carrier

An `ObsTrace Event` is either a **finite** event list or an **infinite** stream
of per-step event lists. Empty and multi-event steps retain their indices.
This differs from an observable stream with one event per index.

## Silently-diverging vs genuinely-infinite

An infinite run may emit no observable events from some point onwards — it
*silently diverges*. We distinguish:

* `IsSilentlyDiverging` — the stream is eventually all-empty: the machine runs
  forever but produces only finitely many observable events.
* `IsGenuinelyInfinite` — the stream has infinitely many non-empty batches:
  observable events are produced without bound.

These two predicates are mutually exclusive. A finite trace is neither.
-/

@[expose] public section

namespace Silmaril.Machine.ObsTrace

universe v

/-- A finite or infinite observation trace.

* `finite events` — a finite list of observable events (the common case for
  terminating or observed-finite executions).
* `infinite stream` — an infinite stream of per-step event-batch lists (for
  infinite executions; each `stream n` may be `[]` for silent steps).

This type is the shared observation carrier for `Machine.BehSet`
and `Machine.InfTrace`.
-/
inductive ObsTrace (Event : Type v) : Type v where
  /-- A finite observation trace: a list of events observed over finitely many steps. -/
  | finite (events : List Event) : ObsTrace Event
  /-- An infinite observation trace: a stream of per-step event lists, where
  `stream n` are the events emitted at step `n` (possibly `[]` for silent
  steps). -/
  | infinite (stream : Nat → List Event) : ObsTrace Event

namespace ObsTrace

variable {Event : Type v}

/-- Coerce a finite event list to an `ObsTrace`. -/
@[inline] def fromFinite (events : List Event) : ObsTrace Event := .finite events

/-- `IsSilentlyDiverging t` holds when `t` is an infinite stream that is
eventually all-empty: the machine runs forever but produces only finitely many
observable events. A finite trace is *not* silently diverging.

Formally: there exists `N` such that `stream n = []` for all `n ≥ N`. -/
def IsSilentlyDiverging : ObsTrace Event → Prop
  | .finite _ => False
  | .infinite stream => ∃ N, ∀ n, N ≤ n → stream n = []

/-- `IsGenuinelyInfinite t` holds when `t` is an infinite stream with
infinitely many non-empty steps: observable events are produced without bound.
A finite trace is *not* genuinely infinite.

Formally: for every `N` there exists `n ≥ N` with `stream n ≠ []`. -/
def IsGenuinelyInfinite : ObsTrace Event → Prop
  | .finite _ => False
  | .infinite stream => ∀ N, ∃ n, N ≤ n ∧ stream n ≠ []

/-- A silently-diverging trace is not genuinely infinite. -/
theorem not_genuinelyInfinite_of_silentlyDiverging {t : ObsTrace Event}
    (hsd : IsSilentlyDiverging t) : ¬ IsGenuinelyInfinite t := by
  cases t with
  | finite _ => exact hsd.elim
  | infinite _ => exact fun hg => hsd.elim fun N hN => (hg N).elim fun n h => h.2 (hN n h.1)

/-- A genuinely-infinite trace is not silently diverging. -/
theorem not_silentlyDiverging_of_genuinelyInfinite {t : ObsTrace Event}
    (hgi : IsGenuinelyInfinite t) : ¬ IsSilentlyDiverging t :=
  fun hsd => not_genuinelyInfinite_of_silentlyDiverging hsd hgi

end ObsTrace

end Silmaril.Machine.ObsTrace
