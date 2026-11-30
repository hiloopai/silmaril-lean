module

public import Silmaril.Servers.Redis.BlockingLists.Defs
import Silmaril.Proofs.Servers.Redis.BlockingLists.Basic

public section

namespace Silmaril.Servers.Redis.BlockingLists

open Data (Limits)

/-- Erasing scheduler-only events from a trace without successful blocking pops yields
the ordinary list-handler schedule, with exactly its replies and final data. -/
theorem ordinary_projection {s next : Scheduler} {events : List Event}
    (trace : Steps s events next) (noPops : ∀ event ∈ events, event.noPop) :
    let log := events.flatMap Event.dataLog
    Data.Lists.run Limits.default s.store (log.map fun op => (op.id, op.req)) = (log, next.store) :=
  Proofs.Servers.Redis.BlockingLists.ordinary_projection trace noPops

/-- A successful completion removes one item on the requested side of a watched key. -/
theorem pop_legal {s next : Scheduler} {id client : Nat} {request : Pop}
    {trigger : Option Key} {key : Key} {item : Bytes}
    (step : Step s (.popped id client request trigger key item) next) :
    key ∈ request.keys ∧ Data.Lists.atomic Limits.default s.store
      (request.command key) (.ok (.bulk item)) next.store :=
  Proofs.Servers.Redis.BlockingLists.pop_legal step

theorem timeout_preserves_store {s next : Scheduler} {id client : Nat}
    (step : Step s (.timeout id client) next) : next.store = s.store := by
  cases step
  rfl

theorem cancel_preserves_store {s next : Scheduler} {client target : Nat} {id : Option Nat}
    (step : Step s (.cancel client target id) next) : next.store = s.store := by
  cases step
  rfl

/-- The post-handler ready phase admits only a wake completion or advancing the ready queue. -/
theorem during_ready {s next : Scheduler} {event : Event}
    (step : Step s event next) (ready : s.ready ≠ []) :
    (∃ id client request trigger key item, event = .popped id client request (some trigger) key item) ∨
      (∃ key, event = .dropReady key) :=
  Proofs.Servers.Redis.BlockingLists.during_ready step ready

/-- Each blocking-pop occurrence has at most one terminal event, across all watched keys
and across success, timeout, and cancellation. Clients may issue a new occurrence. -/
theorem at_most_once {lists : Key → Option (Bytes × List Bytes)} {now : Time} {next : Scheduler} {events : List Event}
    (trace : Steps (.initial lists now) events next) :
    (events.filterMap Event.completionId).Nodup :=
  Proofs.Servers.Redis.BlockingLists.at_most_once trace

end Silmaril.Servers.Redis.BlockingLists
