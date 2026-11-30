module

import Silmaril.Servers.Redis.ObjectStore.Thms

namespace Silmaril.Servers.Redis.ObjectStoreBridge

open Silmaril.Servers.State

private def key : Key := [0, 255]
private def payload : Bytes := [13, 10, 255, 0]

/-! The read starts first and returns first. The overlapping write executes first, so the
read observes its exact bytes. Invocation IDs and event positions are independent. -/
private def read : Redis.Invocation := ⟨41, 1, .get key, 4, 12⟩
private def write : Redis.Invocation := ⟨7, 0, .set key payload, 6, 16⟩
private def input : Redis.History := [read, write]

private def outcome : Redis.Observation :=
  ([⟨7, write.command, .ok⟩, ⟨41, read.command, .bulk payload⟩],
    Redis.Store.empty.write key (some (.string payload)))

private def events : Events :=
  [(4, .call 41 .get), (6, .call 7 (.put payload)), (12, .ret 41 (.value (some payload))),
    (16, .ret 7 .ack)]

private theorem admitted : AtKey key input := by
  intro inv hinv
  simp only [input, List.mem_cons, List.not_mem_nil, or_false] at hinv
  rcases hinv with rfl | rfl
  · exact ⟨.get, rfl⟩
  · exact ⟨.put payload, rfl⟩

private theorem concurrent : Redis.concurrent Redis.Store.empty input outcome := by
  refine ⟨[write, read], ?_, rfl⟩
  unfold Redis.Linearization Redis.History.Valid Redis.Invocation.Precedes
  decide

private theorem observed : Observes key input outcome events := by
  constructor
  · unfold events
    decide
  · intro pos id req
    cases req <;>
      simp [events, input, read, write, command, operation, Kv.Operation.command] <;> grind
  · intro pos id resp
    simp [events, input, read, write, outcome, projectReply]
    grind

example : (ObjectStore.strong Bytes).Hists events.history :=
  strong_of_concurrent admitted concurrent observed

/-! Delete counts differ at Redis, even though both operations acknowledge at the object API.
An empty byte string remains observably different from a missing value. -/
private def mutations : List (Nat × Redis.Command) :=
  [(0, .del key []), (1, .set key []), (2, .get key), (3, .del key []), (4, .get key)]

example : (Redis.run Redis.Store.empty mutations).1.map Op.resp =
    [.integer 0, .ok, .bulk [], .integer 1, .null] := by decide

example : ((Redis.run Redis.Store.empty mutations).1.filterMap (projectOp key)).map Op.resp =
    [.ack, .ack, .value (some []), .ack, .value none] := by decide

example : projectCommand key (.del key [key]) = none := rfl
example : projectCommand key (.get []) = none := by decide

example : (ObjectStore.replicated Bytes 1).Hists staleEvents.history ∧
    ¬ (ObjectStore.strong Bytes).Hists staleEvents.history :=
  ⟨stale_replicated, stale_not_strong⟩

end Silmaril.Servers.Redis.ObjectStoreBridge
