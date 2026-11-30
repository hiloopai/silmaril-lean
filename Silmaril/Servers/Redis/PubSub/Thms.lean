module

public import Silmaril.Servers.Redis.PubSub.Defs
import Silmaril.Proofs.Servers.Redis.PubSub.Basic

public section

namespace Silmaril.Servers.Redis.PubSub

variable {clients : Nat} {Data : Type}

/-- The roster of recipients is exactly the clients subscribed to the channel. -/
theorem mem_recipients (registry : Registry clients) (client : Fin clients) (channel : Bytes) :
    client ∈ registry.recipients channel ↔ channel ∈ (registry client).channels.val :=
  Proofs.Servers.Redis.PubSub.mem_recipients registry client channel

/-- Each direct subscriber occurs once in the roster of recipients. -/
theorem recipients_nodup (registry : Registry clients) (channel : Bytes) :
    (registry.recipients channel).Nodup :=
  Proofs.Servers.Redis.PubSub.recipients_nodup registry channel

/-- An admitted publish emits exactly one message to each current direct subscriber.
Every other connection sees no message, as does every connection after rejection. -/
theorem publish_messages (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .publish channel payload)
    (client : Fin clients) :
    ((stepRegistry registry req).1 client).filterMap Output.message? =
      if registry.canPublish req.client && registry.subscribed client channel then [(channel, payload)]
      else [] :=
  Proofs.Servers.Redis.PubSub.publish_messages registry command client

/-- The successful publisher's integer counts the clients whose output contains a message. -/
theorem publish_count (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .publish channel payload)
    (allowed : registry.canPublish req.client = true) :
    let output := (stepRegistry registry req).1
    (output req.client).head? = some (.integer
      ((List.finRange clients).filter fun client =>
        !((output client).filterMap Output.message?).isEmpty).length) :=
  Proofs.Servers.Redis.PubSub.publish_count registry command allowed

/-- A RESP3 publisher subscribed to the channel sees the integer before its own push. -/
theorem publish_self (registry : Registry clients) {req : Request clients}
    {channel payload : Bytes} (command : req.command = .publish channel payload)
    (protocol : (registry req.client).protocol = .resp3)
    (subscribed : registry.subscribed req.client channel = true) :
    (stepRegistry registry req).1 req.client =
      [.integer (registry.recipients channel).length, .push (.message channel payload)] :=
  Proofs.Servers.Redis.PubSub.publish_self registry command protocol subscribed

/-- The whole ordinary session, including stores and DB selections, is preserved. -/
theorem step_preserves_session (server : Server Data clients) (req : Request clients) :
    (step server req).2.session = server.session :=
  Proofs.Servers.Redis.PubSub.step_preserves_session server req

/-- Erasing the ordinary session before execution leaves the same identified outputs
and registry. Any stores and DB selections carried by the full run are preserved. -/
theorem run_projection (server : Server Data clients) (schedule : List (Nat × Request clients)) :
    run server schedule =
      let (log, registry) := runRegistry server.registry schedule
      (log, { server with registry }) :=
  Proofs.Servers.Redis.PubSub.run_projection server schedule

/-- The recipient's message stream is exactly the eligible publish subsequence in
server execution order, retaining occurrence identity through changes in membership. -/
theorem messages_in_publish_order (registry : Registry clients) (client : Fin clients)
    (schedule : List (Nat × Request clients)) :
    messagesFor client (runRegistry registry schedule).1 =
      eligiblePublications client registry schedule :=
  Proofs.Servers.Redis.PubSub.messages_in_publish_order registry client schedule

end Silmaril.Servers.Redis.PubSub
