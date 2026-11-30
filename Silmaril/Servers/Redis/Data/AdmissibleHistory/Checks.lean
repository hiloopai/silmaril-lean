module

import all Silmaril.Servers.Redis.Data.Hash.Defs
import all Silmaril.Servers.Redis.Data.Lists.Defs
import Silmaril.Servers.Redis.Data.AdmissibleHistory.Thms

namespace Silmaril.Servers.Redis.Data.AdmissibleHistory

private def key : Key := [0, 255]
private def a : Hash.Field := ([1], [11])
private def b : Hash.Field := ([2], [22])
private def hash : HashValue := ⟨[b, a], by decide, by decide⟩
private def final : Store := Store.empty.write key (some (.hash hash))

private def write : Invocation Request := ⟨7, 0, .inl (.inl (.inr (.hset key a [b]))), 0, 3⟩
private def read : Invocation Request := ⟨8, 0, .inl (.inl (.inr (.hgetall key))), 2, 5⟩
private def len : Invocation Request := ⟨2, 1, .inl (.inl (.inl (Sequential.ofList (.llen key)))), 1, 4⟩

private def order : Redis.History Request := [write, len, read]

private def history (reverse : Bool) : Completed Request Response :=
  ⟨[read, write, len], fun id =>
    if id = 7 then .ok (.integer 2)
    else if id = 2 then .error .wrongType
    else .ok (Hash.Projection.pairs.reply (if reverse then [a, b] else [b, a]))⟩

private theorem mixed_replay (reverse : Bool) :
    replay (atomic Limits.default) Store.empty (history reverse, [1, 1, 0])
      (serialLog (history reverse).reply order, final) := by
  refine ⟨order, rfl, rfl, .cons (q' := final) ?_ (.cons (q' := final) ?_ (.cons ?_ (.nil final)))⟩
  · exact ⟨_, rfl, rfl, rfl⟩
  · rfl
  · refine ⟨_, rfl, ?_, rfl⟩
    cases reverse
    · exact ⟨[b, a], .refl _, rfl⟩
    · exact ⟨[a, b], .swap _ _ [], rfl⟩

example (reverse : Bool) :
    admissible (atomic Limits.default) Store.empty (history reverse)
      (serialLog (history reverse).reply order, final) :=
  replay_sound (mixed_replay reverse)

example (reverse : Bool) :
    project (atomic Limits.default) Store.empty (history reverse, [1, 1, 0])
      (serialTrace (serialLog (history reverse).reply order), final) :=
  ⟨_, mixed_replay reverse, rfl⟩

example : serialLog (history false).reply order ≠ serialLog (history true).reply order := by
  intro same
  cases congrArg (fun log => (log[2]?.map State.Op.resp)) same

-- The first listed call is the pipelined read. Its same-client write is still pending.
example : Redis.Trace.scSchedule? (history false).calls [0, 0, 0] = none := by decide

-- The decoder consumes the whole finite history and the whole choice list.
example : Redis.Trace.scSchedule? (history false).calls [1, 1] = none := by decide
example : Redis.Trace.scSchedule? (history false).calls [1, 1, 0, 0] = none := by decide

-- Choosing LLEN first is permitted by program order, but produces a different concrete reply.
example (outcome : Outcome Request Response) :
    ¬ replay (atomic Limits.default) Store.empty (history false, [2, 1, 0]) outcome := by
  obtain ⟨log, ending⟩ := outcome
  rintro ⟨chosen, decoded, rfl, execution⟩
  have found : Redis.Trace.scSchedule? (history false).calls [2, 1, 0] =
      some [len, write, read] := rfl
  rw [found] at decoded
  obtain rfl := Option.some.inj decoded
  cases execution with
  | cons step _ =>
    change ((.ok (.integer 0) : Response), Store.empty) = (.error .wrongType, _) at step
    cases step

end Silmaril.Servers.Redis.Data.AdmissibleHistory
