module

import Silmaril.Servers.Redis.ClockedTransaction.Effects.Thms

namespace Silmaril.Servers.Redis.ClockedTransaction.Effects

open ClockedSession (Server)
open Data.ClockedStore (Entry)
open Data (Limits)

private def k : Key := [0, 255]
private def other : Key := [255, 0]
private def t10 : Lifetime.Millis := ⟨10, by decide⟩
private def t11 : Lifetime.Millis := ⟨11, by decide⟩
private def live : Entry := ⟨.string [9], none⟩

private def server (now : Lifetime.Millis) (entry : Entry) : Server :=
  .init now 2 (fun key => if key = k then some entry else none)

private def origin (id : Nat) (handler : Handler) : Invocation Handler :=
  ⟨id, 4, handler, 2 * id, 2 * id + 1⟩

private def data (id : Nat) (command : Data.ClockedStore.Command) : Invocation Handler :=
  origin id (.session (.session (.data command)))

private def observed (s : Server) (command : Data.ClockedStore.Command) :=
  (execute Limits.default s (data 1 command)).map (fun r => (r.slot.reply, r.effects))

private def observation (reply : Data.ClockedStore.Response) (effects : List Effect) :
    Except Exclusion (HandlerReply × List Effect) :=
  .ok (.session (.session (.data reply)), effects)

private def effect (db : Nat) (key : Key) (kind : Kind) : Effect := ⟨⟨db, key⟩, kind⟩

-- Apply at successive execution positions, using the original SELECT and SET calls.
-- The same-value SET in DB1 leaves the retained entry intact and still emits a touch.
example :
    (do
      let selected ← execute Limits.default (server t10 live)
        (origin 7 (.session (.session (.select 1))))
      let written ← execute Limits.default selected.slot.after (data 8 (.at k (.value (.set [9]))))
      let db0 := (written.slot.after.database 0).bind (·.entries k)
      let db1 := (written.slot.after.database 1).bind (·.entries k)
      pure (selected.effects, written.slot.origin, written.effects, db0, db1)) =
      Except.ok ([], data 8 (.at k (.value (.set [9]))), [effect 1 k .write], some live, some live) :=
  rfl

-- The stale entry is retained when inspected. The later handler signals first
-- with the key absent and then again with the recreated key retained.
example :
    let s := server t11 { live with deadline := some t10 }
    let touches := (execute Limits.default s (data 1 (.at k (.value (.set [9]))))).map
      (fun r => r.effects.map fun e => (e.kind, e.retainedAfter))
    ((s.database 0).any (fun db => expired db k .lookup),
      (s.database 0).bind (·.entries k), touches) =
      (true, some { live with deadline := some t10 }, .ok [(.passiveExpiry, false), (.write, true)]) :=
  rfl

example :
    let s := server t11 { live with deadline := some t10 }
    (observed s (.at k (.value (.setrange (-1) [9]))),
      observed s (.at k (.value (.setrange 9223372036854775807 [9]))),
      observed s (.at k (.setExpiry .pexpire [43] []))) =
      (observation (.error (.data .offsetOutOfRange)) [],
        observation (.error (.data .stringTooLarge)) [effect 0 k .passiveExpiry],
        observation (.error .integerOutOfRange) []) := rfl

example :
    let s := server t10 { live with deadline := some t10 }
    (observed s (.at k (.query .pttl)), (sample s 0 k).map Prod.fst,
      observed s (.at k (.setExpiry .pexpire [48] []))) =
      (observation (.ok (.integer 0)) [], .ok [effect 0 k .activeExpiry],
        observation (.ok (.integer 1)) [effect 0 k .deadlineDelete]) := rfl

example :
    let s := server t10 { live with deadline := some t11 }
    (observed s (.at k (.setExpiry .pexpire [49] [])),
      observed s (.at k (.setExpiry .pexpire [49] [[71, 84]])),
      observed s (.at k .persist)) =
      (observation (.ok (.integer 1)) [effect 0 k .deadlineSet],
        observation (.ok (.integer 0)) [], observation (.ok (.integer 1)) [effect 0 k .persist]) := rfl

example :
    let s := Server.init t11 1 (fun key =>
      if key = k then some live
      else if key = other then some { live with deadline := some t10 }
      else none)
    observed s (.del [1] [k, other, k, other]) =
      observation (.ok (.integer 1)) [effect 0 k .delete, effect 0 other .passiveExpiry] := rfl

example :
    let s := server t10 live
    (observed s (.at k (.value (.append []))), observed s (.at k (.value (.setrange 0 []))),
      observed s (.at k (.value (.setrange 0 [9])))) =
      (observation (.ok (.integer 1)) [effect 0 k .write], observation (.ok (.integer 1)) [],
        observation (.ok (.integer 1)) [effect 0 k .write]) := rfl

example :
    let s := server t10 live
    ((execute Limits.default s (data 1 (.at k (.value .lpop)))).map Result.effects,
      (sample s 2 k).map Prod.fst) = (.error .outsideProfile, .error (.missingDatabase 2)) := rfl

end Silmaril.Servers.Redis.ClockedTransaction.Effects
