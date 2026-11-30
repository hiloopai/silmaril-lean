module

public import Silmaril.Servers.Redis.Data.Sequential.Defs
public import Silmaril.Servers.Redis.Data.Thms
import Silmaril.Proofs.Servers.Redis.Data.Sequential

public section

namespace Silmaril.Servers.Redis.Data.Sequential

variable {Left Right : Type}

@[simp] theorem sumStep_inl (left : Step Left) (right : Step Right) (store : Store)
    (command : Left) : sumStep left right store (.inl command) = left store command := rfl

@[simp] theorem sumStep_inr (left : Step Left) (right : Step Right) (store : Store)
    (command : Right) : sumStep left right store (.inr command) = right store command := rfl

@[simp] theorem sumAtomic_inl (left : State.Atomic Store Left Response)
    (right : State.Atomic Store Right Response) (store : Store) (command : Left)
    (response : Response) (next : Store) :
    sumAtomic left right store (.inl command) response next ↔ left store command response next :=
  Iff.rfl

@[simp] theorem sumAtomic_inr (left : State.Atomic Store Left Response)
    (right : State.Atomic Store Right Response) (store : Store) (command : Right)
    (response : Response) (next : Store) :
    sumAtomic left right store (.inr command) response next ↔ right store command response next :=
  Iff.rfl

theorem sumAtomic_ofFun (left : Step Left) (right : Step Right) :
    sumAtomic (State.Atomic.ofFun left) (State.Atomic.ofFun right) =
      State.Atomic.ofFun (sumStep left right) := by
  funext store command response next
  cases command <;> rfl

/-- A request map that preserves steps also preserves IDs, order, replies and final store. -/
theorem run_map {Req Req' : Type} (f : Req → Req') (source : Step Req) (target : Step Req')
    (dispatch : ∀ store command, target store (f command) = source store command)
    (store : Store) (schedule : Schedule Req) :
    Redis.runSchedule target store (mapSchedule f schedule) =
      mapObservation f (Redis.runSchedule source store schedule) :=
  Proofs.Servers.Redis.Data.Sequential.run_map f source target dispatch store schedule

/-- Exact dispatch preserves and reflects legality of a mapped operation log. -/
theorem legal_map_iff {Req Req' : Type} (f : Req → Req')
    (source : State.Atomic Store Req Response) (target : State.Atomic Store Req' Response)
    (dispatch : ∀ store command response next,
      target store (f command) response next ↔ source store command response next)
    (store next : Store) (log : List (State.Op Req Response)) :
    State.Legal target store (log.map (State.Op.map f id)) next ↔
      State.Legal source store log next :=
  Proofs.Servers.Redis.Data.Sequential.legal_map_iff f source target dispatch store next log

@[simp] theorem step_data (limits : Limits) (store : Store) (command : Data.Command) :
    step limits store (ofData command) = Data.step limits store command := rfl

@[simp] theorem step_list (limits : Limits) (store : Store) (command : Lists.Command) :
    step limits store (ofList command) = Lists.step limits store (.inr command) := rfl

theorem atomic_eq_sum (limits : Limits) :
    atomic limits = sumAtomic (Data.atomic limits)
      (fun store command => Lists.atomic limits store (.inr command)) :=
  (sumAtomic_ofFun (Data.step limits) _).symm

@[simp] theorem atomicWithHash_base (limits : Limits) (store : Store) (command : Request)
    (response : Response) (next : Store) :
    atomicWithHash limits store (.inl command) response next ↔
      atomic limits store command response next := Iff.rfl

@[simp] theorem atomicWithHash_hash (limits : Limits) (store : Store) (command : Hash.Command)
    (response : Response) (next : Store) :
    atomicWithHash limits store (.inr command) response next ↔
      Hash.atomic store command response next := Iff.rfl

theorem legalWithHash_base_iff (limits : Limits) (store next : Store)
    (log : List (State.Op Request Response)) :
    State.Legal (atomicWithHash limits) store (log.map (State.Op.map Sum.inl id)) next ↔
      State.Legal (atomic limits) store log next :=
  legal_map_iff Sum.inl _ _ (atomicWithHash_base limits) store next log

theorem run_data (limits : Limits) (store : Store) (schedule : Schedule Data.Command) :
    run limits store (mapSchedule ofData schedule) =
      mapObservation ofData (Data.run limits store schedule) :=
  run_map ofData (Data.step limits) (step limits) (step_data limits) store schedule

theorem step_legacy (limits : Limits) (store : Redis.Store) (command : Redis.Command) :
    step limits (Legacy.embedStore store) (ofData (Legacy.embedCommand command)) =
      let result := Redis.step store command
      (Legacy.embedReply result.1, Legacy.embedStore result.2) :=
  Legacy.step_agrees limits store command

theorem run_legacy (limits : Limits) (store : Redis.Store) (schedule : List (Nat × Redis.Command)) :
    run limits (Legacy.embedStore store) (mapSchedule ofData (Legacy.embedSchedule schedule)) =
      mapObservation ofData (Legacy.embedObservation (Redis.run store schedule)) := by
  rw [run_data, Legacy.run_agrees]

end Silmaril.Servers.Redis.Data.Sequential
