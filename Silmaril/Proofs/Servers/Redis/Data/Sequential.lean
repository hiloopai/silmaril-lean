module

public import Silmaril.Servers.Redis.Data.Sequential.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.Data.Sequential

open Silmaril.Servers
open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.Data.Sequential

theorem run_map {Req Req' : Type} (f : Req → Req') (source : Step Req) (target : Step Req')
    (dispatch : ∀ store command, target store (f command) = source store command)
    (store : Data.Store) (schedule : Schedule Req) :
    Redis.runSchedule target store (mapSchedule f schedule) =
      mapObservation f (Redis.runSchedule source store schedule) := by
  induction schedule generalizing store with
  | nil => rfl
  | cons request rest ih =>
    obtain ⟨id, command⟩ := request
    change Redis.runSchedule target store ((id, f command) :: mapSchedule f rest) = _
    simp only [Redis.runSchedule, dispatch, ih]
    rfl

theorem legal_map_iff {Req Req' : Type} (f : Req → Req')
    (source : State.Atomic Data.Store Req Data.Response)
    (target : State.Atomic Data.Store Req' Data.Response)
    (dispatch : ∀ store command response next,
      target store (f command) response next ↔ source store command response next)
    (store next : Data.Store) (log : List (State.Op Req Data.Response)) :
    State.Legal target store (log.map (State.Op.map f id)) next ↔
      State.Legal source store log next := by
  induction log generalizing store with
  | nil => rfl
  | cons op rest ih => simp only [List.map_cons, State.Legal, State.Op.map, id, dispatch, ih]

end Silmaril.Proofs.Servers.Redis.Data.Sequential
