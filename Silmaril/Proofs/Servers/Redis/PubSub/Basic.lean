module

public import Silmaril.Servers.Redis.PubSub.Defs

public section

namespace Silmaril.Proofs.Servers.Redis.PubSub

open Silmaril.Servers.Redis (Bytes runSchedule)
open Silmaril.Servers.Redis.PubSub
open Silmaril.Servers.Redis.PubSub.Internal

variable {clients : Nat} {Data : Type}

theorem mem_recipients (registry : Registry clients) (client : Fin clients) (channel : Bytes) :
    client ∈ registry.recipients channel ↔ channel ∈ (registry client).channels.val := by
  simp [Registry.recipients, Registry.subscribed, List.mem_finRange]

theorem recipients_nodup (registry : Registry clients) (channel : Bytes) :
    (registry.recipients channel).Nodup :=
  (List.nodup_finRange clients).filter _

theorem publish_messages (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .publish channel payload)
    (client : Fin clients) :
    ((stepRegistry registry req).1 client).filterMap Output.message? =
      if registry.canPublish req.client && registry.subscribed client channel then [(channel, payload)]
      else [] := by
  cases protocol : (registry client).protocol <;>
    cases allowed : registry.canPublish req.client <;>
    cases subscribed : registry.subscribed client channel <;>
    by_cases actor : client = req.client <;>
    simp_all [stepRegistry, Protocol.wrap, Output.message?] <;> rfl

theorem publish_count (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .publish channel payload)
    (allowed : registry.canPublish req.client = true) :
    let output := (stepRegistry registry req).1
    (output req.client).head? = some (.integer
      ((List.finRange clients).filter fun client =>
        !((output client).filterMap Output.message?).isEmpty).length) := by
  have recipients : registry.recipients channel =
      (List.finRange clients).filter fun client =>
        !(((stepRegistry registry req).1 client).filterMap Output.message?).isEmpty := by
    apply List.filter_congr
    intro client _
    rw [publish_messages registry command client, allowed]
    cases registry.subscribed client channel <;> rfl
  dsimp only
  rw [← recipients]
  simp [stepRegistry, command, allowed]

theorem publish_self (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .publish channel payload)
    (protocol : (registry req.client).protocol = .resp3)
    (subscribed : registry.subscribed req.client channel = true) :
    (stepRegistry registry req).1 req.client =
      [.integer (registry.recipients channel).length, .push (.message channel payload)] := by
  simp [stepRegistry, command, Registry.canPublish, protocol, subscribed, Protocol.wrap]

theorem step_preserves_session (server : Server Data clients) (req : Request clients) :
    (step server req).2.session = server.session := rfl

theorem run_projection (server : Server Data clients) (schedule : List (Nat × Request clients)) :
    run server schedule =
      let (log, registry) := runRegistry server.registry schedule
      (log, { server with registry }) := by
  induction schedule generalizing server with
  | nil => cases server; rfl
  | cons occurrence rest ih =>
    obtain ⟨id, req⟩ := occurrence
    simp only [runSchedule, step, ih]

private theorem confirmation_message (protocol : Protocol) (event : Confirmation) :
    (protocol.wrap (.confirmation event)).message? = none := by
  cases protocol <;> rfl

private theorem step_messages (registry : Registry clients) (req : Request clients)
    (client : Fin clients) :
    ((stepRegistry registry req).1 client).filterMap Output.message? =
      match req.command with
      | .publish channel payload =>
        if registry.canPublish req.client && registry.subscribed client channel then [(channel, payload)]
        else []
      | _ => [] := by
  cases command : req.command with
  | subscribe channel rest =>
    by_cases actor : client = req.client <;>
      simp [stepRegistry, command, confirm, actor, confirmation_message]
  | unsubscribe channels =>
    cases channels <;> by_cases actor : client = req.client <;>
      simp [stepRegistry, command, confirm, actor, confirmation_message]
  | publish channel payload => exact publish_messages registry command client

theorem messages_in_publish_order (registry : Registry clients) (client : Fin clients)
    (schedule : List (Nat × Request clients)) :
    messagesFor client (runRegistry registry schedule).1 =
      eligiblePublications client registry schedule := by
  induction schedule generalizing registry with
  | nil => rfl
  | cons occurrence rest ih =>
    obtain ⟨id, req⟩ := occurrence
    simp only [runSchedule, messagesFor, List.flatMap_cons, eligiblePublications]
    rw [step_messages registry req client]
    change _ ++ messagesFor client (runRegistry (stepRegistry registry req).2 rest).1 = _
    rw [ih]
    cases req.command with
    | subscribe | unsubscribe => rfl
    | publish channel payload =>
      by_cases eligible : (registry.canPublish req.client && registry.subscribed client channel) = true <;>
        simp [eligible]

end Silmaril.Proofs.Servers.Redis.PubSub
