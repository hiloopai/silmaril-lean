module

public import Silmaril.Servers.Redis.Defs

public section

namespace Silmaril.Proofs.Servers.Redis

open Silmaril.Servers.Redis Silmaril.Servers

theorem error_preserves_store {store next : Store} {command : Command} {reason : ExecutionError}
    (h : step store command = (.error reason, next)) : next = store := by
  cases command with
  | get key => cases hk : store key with
    | none => simp [step, hk] at h
    | some value => cases value <;> simp_all [step]
  | set => simp [step] at h
  | del => simp [step, deleteKeys] at h
  | lpush key => cases hk : store key with
    | none => simp [step, hk] at h
    | some value => cases value <;> simp_all [step]
  | lpop key => cases hk : store key with
    | none => simp [step, hk] at h
    | some value => cases value with
      | string => simp_all [step]
      | list head tail => cases tail <;> simp [step, hk] at h

theorem run_legal {S Req Resp : Type} (handle : S → Req → Resp × S)
    (store : S) (schedule : List (Nat × Req)) :
    State.Legal (State.Atomic.ofFun handle) store
      (runSchedule handle store schedule).1 (runSchedule handle store schedule).2 := by
  induction schedule generalizing store with
  | nil => rfl
  | cons request rest ih =>
    obtain ⟨id, command⟩ := request
    cases h : handle store command with
    | mk reply next =>
      simpa [runSchedule, h, State.Legal] using
        (show ∃ next', State.Atomic.ofFun handle store command reply next' ∧
          State.Legal (State.Atomic.ofFun handle) next' (runSchedule handle next rest).1
            (runSchedule handle next rest).2 from ⟨next, h, ih next⟩)

theorem run_occurrences {S Req Resp : Type} (handle : S → Req → Resp × S)
    (store : S) (schedule : List (Nat × Req)) :
    (runSchedule handle store schedule).1.map (fun op => (op.id, op.req)) = schedule := by
  induction schedule generalizing store with
  | nil => rfl
  | cons request rest ih =>
    obtain ⟨id, command⟩ := request
    simp [runSchedule, ih]

theorem run_append {S Req Resp : Type} (handle : S → Req → Resp × S)
    (store : S) (first second : List (Nat × Req)) :
    runSchedule handle store (first ++ second) =
      let left := runSchedule handle store first
      let right := runSchedule handle left.2 second
      (left.1 ++ right.1, right.2) := by
  induction first generalizing store with
  | nil => simp [runSchedule]
  | cons request rest ih =>
    obtain ⟨id, command⟩ := request
    simp [runSchedule, ih]

theorem sequentialFragment_inf (first second : Features) :
    sequentialFragment (first ∩ second) =
      sequentialFragment first ⊓ sequentialFragment second := by
  funext store commands outcome
  apply propext
  constructor
  · rintro ⟨admitted, result⟩
    exact ⟨⟨fun c hc => (admitted c hc).1, result⟩, ⟨fun c hc => (admitted c hc).2, result⟩⟩
  · rintro ⟨⟨left, result⟩, ⟨right, _⟩⟩
    exact ⟨fun c hc => ⟨left c hc, right c hc⟩, result⟩

end Silmaril.Proofs.Servers.Redis
