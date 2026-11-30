module

public import Silmaril.Servers.Redis.Session.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.PubSub

inductive Protocol where
  | resp2 | resp3
  deriving DecidableEq, Repr

/-- Decoded commands after lookup and arity checks. An empty unsubscribe argument
list invokes the no-argument form. Channel names and messages are octet sequences. -/
inductive Command where
  | subscribe (first : Bytes) (rest : List Bytes)
  | unsubscribe (channels : List Bytes)
  | publish (channel message : Bytes)
  deriving DecidableEq, Repr

inductive Confirmation where
  | subscribed (channel : Bytes) (count : Nat)
  | unsubscribed (channel : Option Bytes) (count : Nat)
  deriving DecidableEq, Repr

inductive Event where
  | confirmation (ack : Confirmation)
  | message (channel payload : Bytes)
  deriving DecidableEq, Repr

/-- Typed output on a connection. A null channel is represented by `none`;
protocol-specific aggregate and null encodings are outside this profile. -/
inductive Output where
  | array (event : Event)
  | push (event : Event)
  | integer (count : Nat)
  | publishForbidden
  deriving DecidableEq, Repr

def Protocol.wrap (protocol : Protocol) : Event → Output :=
  match protocol with
  | .resp2 => .array
  | .resp3 => .push

/-- A finite collection of distinct direct channel names. Its list order is
only a representation of membership. -/
abbrev Channels := { channels : List Bytes // channels.Nodup }

def Channels.empty : Channels := ⟨[], .nil⟩

def Channels.add (channels : Channels) (channel : Bytes) : Channels :=
  if h : channel ∈ channels.val then channels
  else ⟨channel :: channels.val, List.nodup_cons.mpr ⟨h, channels.property⟩⟩

def Channels.remove (channels : Channels) (channel : Bytes) : Channels :=
  ⟨channels.val.erase channel, channels.property.erase channel⟩

structure Connection where
  protocol : Protocol
  channels : Channels := Channels.empty

/-- A fixed finite roster of live connections, with an independent protocol
and direct channel collection for each. -/
abbrev Registry (clients : Nat) := Fin clients → Connection

def Registry.init {clients : Nat} (protocol : Fin clients → Protocol) : Registry clients :=
  fun client => { protocol := protocol client }

/-- The pinned server walks its channel dictionary for no-argument UNSUBSCRIBE.
Each dispatch can supply a permutation of the current channels. -/
abbrev UnsubscribeOrder := (channels : Channels) → { order : List Bytes // order.Perm channels.val }

structure Request (clients : Nat) where
  client : Fin clients
  command : Command
  unsubscribeOrder : UnsubscribeOrder := fun channels => ⟨channels.val, .refl _⟩

/-- Per-connection output in enqueue order, with no order across connections. -/
abbrev Observation (clients : Nat) := Fin clients → List Output

variable {clients : Nat}

def Registry.subscribed (registry : Registry clients) (client : Fin clients) (channel : Bytes) : Bool :=
  (registry client).channels.val.contains channel

def Registry.canPublish (registry : Registry clients) (client : Fin clients) : Bool :=
  (registry client).protocol == .resp3 || (registry client).channels.val.isEmpty

def Registry.recipients (registry : Registry clients) (channel : Bytes) : List (Fin clients) :=
  (List.finRange clients).filter fun client => registry.subscribed client channel

namespace Internal

def updateChannels (update : Channels → Bytes → Channels) (ack : Bytes → Nat → Confirmation) :
    Channels → List Bytes → List Confirmation × Channels
  | channels, [] => ([], channels)
  | channels, channel :: rest =>
    let next := update channels channel
    let (events, final) := updateChannels update ack next rest
    (ack channel next.val.length :: events, final)

def unsubscribeAllEvents : List Bytes → List Confirmation
  | [] => []
  | channel :: rest => .unsubscribed (some channel) rest.length :: unsubscribeAllEvents rest

def confirm (registry : Registry clients) (actor : Fin clients)
    (events : List Confirmation) (channels : Channels) : Observation clients × Registry clients :=
  (fun client =>
    if client = actor then events.map ((registry actor).protocol.wrap ∘ .confirmation) else [],
   fun client => if client = actor then { registry actor with channels } else registry client)

end Internal

open Internal in

/-- Apply one decoded command. For a self-publish in RESP3 the publisher's integer
reply precedes the message in that connection's output. -/
def stepRegistry (registry : Registry clients) (req : Request clients) :
    Observation clients × Registry clients :=
  let actor := req.client
  let channels := (registry actor).channels
  match req.command with
  | .subscribe first rest =>
    let (events, next) := updateChannels Channels.add .subscribed channels (first :: rest)
    confirm registry actor events next
  | .unsubscribe [] =>
    let order := (req.unsubscribeOrder channels).val
    let events := if order.isEmpty then [.unsubscribed none 0] else unsubscribeAllEvents order
    confirm registry actor events Channels.empty
  | .unsubscribe (channel :: rest) =>
    let (events, next) := updateChannels Channels.remove (fun c => .unsubscribed (some c))
      channels (channel :: rest)
    confirm registry actor events next
  | .publish channel payload =>
    if registry.canPublish actor then
      let count := (registry.recipients channel).length
      (fun client =>
        (if client = actor then [.integer count] else []) ++
          (if registry.subscribed client channel then
            [(registry client).protocol.wrap (.message channel payload)] else []),
       registry)
    else
      (fun client => if client = actor then [.publishForbidden] else [], registry)

/-- Logical databases and selections are carried alongside the standalone profile. -/
structure Server (Data : Type) (clients : Nat) where
  session : Session.ServerState Data
  registry : Registry clients

def step {Data : Type} (server : Server Data clients) (req : Request clients) :
    Observation clients × Server Data clients :=
  let (out, registry) := stepRegistry server.registry req
  (out, { server with registry })

abbrev runRegistry {clients : Nat} := Redis.runSchedule (@stepRegistry clients)
abbrev run {Data : Type} {clients : Nat} := Redis.runSchedule (step (Data := Data) (clients := clients))

def Output.message? : Output → Option (Bytes × Bytes)
  | .array (.message channel payload) | .push (.message channel payload) => some (channel, payload)
  | _ => none

/-- Project only direct messages at one recipient, retaining the originating
publish occurrence ID even when successive payloads are identical. -/
def messagesFor (client : Fin clients)
    (log : List (State.Op (Request clients) (Observation clients))) : List (Nat × Bytes × Bytes) :=
  log.flatMap fun op => ((op.resp client).filterMap Output.message?).map fun msg => (op.id, msg)

/-- The eligible publishes in execution order, using membership immediately
before each command. This specification inspects requests and registry states. -/
def eligiblePublications (client : Fin clients) :
    Registry clients → List (Nat × Request clients) → List (Nat × Bytes × Bytes)
  | _, [] => []
  | registry, (id, req) :: rest =>
    let tail := eligiblePublications client (stepRegistry registry req).2 rest
    match req.command with
    | .publish channel payload =>
      if registry.canPublish req.client && registry.subscribed client channel then
        (id, channel, payload) :: tail
      else tail
    | _ => tail

end Silmaril.Servers.Redis.PubSub
