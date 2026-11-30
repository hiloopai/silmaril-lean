module

import Silmaril.Servers.Redis.PubSub.Thms

namespace Silmaril.Servers.Redis.PubSub.Checks

private def channel : Bytes := [0x61, 0x00, 0xff]
private def other : Bytes := [0x61, 0x00, 0xfe]
private def payload : Bytes := [0x00, 0xff]

private def initial : Registry 4 :=
  Registry.init fun client => if client = 2 then .resp3 else .resp2

private def schedule : List (Nat × Request 4) :=
  [(5, ⟨1, .unsubscribe [], defaultOrder⟩),
   (9, ⟨1, .subscribe channel [channel, []], defaultOrder⟩),
   (7, ⟨2, .subscribe channel [], defaultOrder⟩),
   (2, ⟨3, .subscribe other [], defaultOrder⟩),
   (8, ⟨1, .publish channel [0x01], defaultOrder⟩),
   (11, ⟨0, .publish channel payload, defaultOrder⟩),
   (4, ⟨2, .publish channel payload, defaultOrder⟩),
   (15, ⟨0, .publish [] [], defaultOrder⟩),
   (14, ⟨1, .unsubscribe [other, [], [], channel], defaultOrder⟩),
   (13, ⟨1, .publish channel [], defaultOrder⟩),
   (20, ⟨2, .unsubscribe [], defaultOrder⟩),
   (19, ⟨0, .publish channel payload, defaultOrder⟩)]
where
  defaultOrder : UnsubscribeOrder := fun channels => ⟨channels.val, .refl _⟩

private def output (client : Fin 4) : List (List Output) :=
  (runRegistry initial schedule).1.map fun op => op.resp client

example : output 0 =
    [[], [], [], [], [], [.integer 2], [], [.integer 1], [], [], [], [.integer 0]] := by decide

example : output 1 =
    [[.array (.confirmation (.unsubscribed none 0))],
     [.array (.confirmation (.subscribed channel 1)),
      .array (.confirmation (.subscribed channel 1)),
      .array (.confirmation (.subscribed [] 2))],
     [], [], [.publishForbidden],
     [.array (.message channel payload)], [.array (.message channel payload)], [.array (.message [] [])],
     [.array (.confirmation (.unsubscribed (some other) 2)),
      .array (.confirmation (.unsubscribed (some []) 1)),
      .array (.confirmation (.unsubscribed (some []) 1)),
      .array (.confirmation (.unsubscribed (some channel) 0))],
     [.integer 1], [], []] := by decide

example : output 2 =
    [[], [], [.push (.confirmation (.subscribed channel 1))], [], [],
     [.push (.message channel payload)], [.integer 2, .push (.message channel payload)], [], [],
     [.push (.message channel [])], [.push (.confirmation (.unsubscribed (some channel) 0))], []] := by
  decide

example : messagesFor 3 (runRegistry initial schedule).1 = [] := by decide

example : messagesFor 2 (runRegistry initial schedule).1 =
    [(11, channel, payload), (4, channel, payload), (13, channel, [])] := by decide

private def massUnsubscribe : List (Nat × Request 4) :=
  [(1, { client := 2, command := .subscribe channel [other, []] }),
   (2, { client := 2, command := .unsubscribe [],
         unsubscribeOrder := fun channels => ⟨channels.val.reverse, channels.val.reverse_perm⟩ }),
   (3, { client := 2, command := .unsubscribe [] })]

example : ((runRegistry initial massUnsubscribe).1.drop 1).map (fun op => op.resp 2) =
    [[.push (.confirmation (.unsubscribed (some channel) 2)),
      .push (.confirmation (.unsubscribed (some other) 1)),
      .push (.confirmation (.unsubscribed (some []) 0))],
     [.push (.confirmation (.unsubscribed none 0))]] := by decide

private def session : Session.ServerState Store :=
  let state := Session.ServerState.empty.write 1 (Store.empty.write channel (some (.string [1])))
  (state.write 2 (Store.empty.write channel (some (.string [2])))).select 1 2

example : (run ⟨session, initial⟩ schedule).2.session = session := by
  rw [run_projection]

end Silmaril.Servers.Redis.PubSub.Checks
