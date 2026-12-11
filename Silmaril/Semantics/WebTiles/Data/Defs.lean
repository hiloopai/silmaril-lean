module

/-!
# Tiles Protocol: Data Passing

An abstract model of the DASL *Tiles Protocol: Data Passing* specification (Robin Berjon,
<https://dasl.ing/tp-data.html>, last updated 2026-07-17; the source revision is pinned in
`docs/projects/numerics/web-tiles-data.md`).

**Normative content** (section "Data Loading Protocol"):

* the protocol is loaded from `/.well-known/web-tiles/data.js` (`modulePath`);
* it exports `addDataHandler`, `removeDataHandler`, `listen` and `sendData` (`Op`);
* a handler receives the *structured clone* of whatever the host sent;
* `removeDataHandler` removes the handler from the list of functions that receive payloads;
* `listen` tells the host the tile is ready, and a tile should always call it when ready;
* `sendData` sends a payload to the host, structured-cloned on the way.

**Examples and runtime guidance**, not normative: the JavaScript example (whose `try`/`catch`
shows that loading the module can fail) and the "Web Runtime Context Notes", which only give
guidance for web runtimes. The note's message `action` strings are in `WebRuntime` below, kept
apart from the abstract operations.

**Explicit parameters.** Nothing here runs JavaScript, a network or `postMessage`.

* Cloning is a pair of functions (`Binding.cloneDown`, `Binding.cloneUp`) that may fail with a
  caller-chosen error type. The specification names the structured clone algorithm but says
  nothing about failure; the model reports a failed clone as `Obs.cloneFailed` and does not say
  whether the runtime throws, returns or drops.
* The handler list is a `Registry`. `Registry.Lawful` records only what the text states:
  adding makes the handler a recipient, removing makes it not one, and neither affects other
  handlers. Multiplicity (adding twice) and invocation order are left to the registry; the
  theorems show that lawful registries disagree on both.
* Acquiring the module is `Acquire`, a partial lookup by path.
* Transport between host and binding is a `Channel` relation between sent and received
  sequences. The specification states no ordering, loss or buffering guarantee, so results
  that need one take the channel as a hypothesis.

**Not modelled, because the specification does not say**: handler identity beyond equality of
the abstract `Handler` type (in JavaScript, function identity), whether one clone is shared by
all handlers (at the value level here they receive equal values), what happens when a handler
throws, whether deliveries before `listen` are dropped, buffered or delivered (a channel or host
choice), repeated `listen` calls, registration lifetime (registrations persist here until
removed), and handlers that change the registry while being dispatched (`Reaction` only lets a
handler call `sendData`).
-/

@[expose] public section

namespace Silmaril.Semantics.WebTiles.Data

universe u v w x y

/-! ## The protocol module and its interface -/

/-- The prefix reserved for protocol resources by *Tiles Protocols*. -/
def wellKnownPrefix : String := "/.well-known/web-tiles/"

/-- Where the data protocol module is loaded from. -/
def modulePath : String := "/.well-known/web-tiles/data.js"

/-- Acquiring the protocol module: a partial lookup by path, supplied by the context. The
    source's example catches a failed import, so absence is part of the interface. -/
abbrev Acquire (Module : Type u) := String → Option Module

/-- The four functions the module exports, as abstract operations. -/
inductive Op (Handler : Type u) (Payload : Type v) where
  | addDataHandler (handler : Handler)
  | removeDataHandler (handler : Handler)
  | listen
  | sendData (payload : Payload)

/-- What the tile tells its host: it is ready (`listen`), or a payload (`sendData`). -/
inductive Up (Payload : Type v) where
  | ready
  | data (payload : Payload)
  deriving DecidableEq, Repr

/-- The direction of a structured clone. -/
inductive Direction where
  | toHost
  | toTile
  deriving DecidableEq, Repr

/-! ## Handler registries -/

/-- The handler list, abstractly. `targets` lists the handlers called for one delivery, in the
    order and with the multiplicity the implementation chooses. -/
structure Registry (Handler : Type u) (Store : Type v) where
  empty : Store
  add : Handler → Store → Store
  remove : Handler → Store → Store
  targets : Store → List Handler

/-- What the specification states about the handler list, at the level of membership. -/
structure Registry.Lawful {Handler : Type u} {Store : Type v} (reg : Registry Handler Store) :
    Prop where
  /-- No handler is set up before `addDataHandler`. -/
  empty_targets : reg.targets reg.empty = []
  /-- `addDataHandler h` sets `h` up to receive data. -/
  mem_add : ∀ h s, h ∈ reg.targets (reg.add h s)
  /-- Adding a handler keeps the others. -/
  mem_add_of_mem : ∀ h g s, g ∈ reg.targets s → g ∈ reg.targets (reg.add h s)
  /-- Adding a handler adds no other. -/
  mem_of_mem_add : ∀ h g s, g ∈ reg.targets (reg.add h s) → g = h ∨ g ∈ reg.targets s
  /-- `removeDataHandler h` removes `h` from the list. -/
  not_mem_remove : ∀ h s, h ∉ reg.targets (reg.remove h s)
  /-- Removing a handler keeps the others. -/
  mem_remove_of_mem : ∀ h g s, g ≠ h → g ∈ reg.targets s → g ∈ reg.targets (reg.remove h s)
  /-- Removing a handler adds none. -/
  mem_of_mem_remove : ∀ h g s, g ∈ reg.targets (reg.remove h s) → g ∈ reg.targets s

/-- A set-like registry: adding a registered handler does nothing, new handlers go last. -/
def Registry.set (Handler : Type u) [DecidableEq Handler] : Registry Handler (List Handler) where
  empty := []
  add h s := if h ∈ s then s else s ++ [h]
  remove h s := s.filter (· != h)
  targets s := s

/-- A set-like registry where new handlers go first. -/
def Registry.newestFirst (Handler : Type u) [DecidableEq Handler] :
    Registry Handler (List Handler) where
  empty := []
  add h s := if h ∈ s then s else h :: s
  remove h s := s.filter (· != h)
  targets s := s

/-- A list registry that keeps duplicates; removal removes every occurrence. -/
def Registry.multi (Handler : Type u) [DecidableEq Handler] : Registry Handler (List Handler) where
  empty := []
  add h s := s ++ [h]
  remove h s := s.filter (· != h)
  targets s := s

/-! ## The binding -/

/-- A context's implementation of the module, with every unstated choice as a parameter.
    `Tv` are tile-side values and `Hv` host-side values. -/
structure Binding (Handler : Type u) (Tv : Type v) (Hv : Type w) (Err : Type x)
    (Store : Type y) where
  registry : Registry Handler Store
  /-- Structured clone from the tile to the host (`sendData`). -/
  cloneUp : Tv → Except Err Hv
  /-- Structured clone from the host to the tile (handler arguments). -/
  cloneDown : Hv → Except Err Tv

/-- Observable effects of the binding. `up` is handed to the host side of the transport. -/
inductive Obs (Handler : Type u) (Tv : Type v) (Hv : Type w) (Err : Type x) where
  | up (signal : Up Hv)
  | call (handler : Handler) (payload : Tv)
  | cloneFailed (direction : Direction) (error : Err)

/-- An event at the binding: the tile calls an operation, or a host payload arrives. -/
inductive Event (Handler : Type u) (Tv : Type v) (Hv : Type w) where
  | op (op : Op Handler Tv)
  | deliver (payload : Hv)

/-- What a handler does when called: here, only the payloads it passes to `sendData`. Handlers
    that change the registry during dispatch are excluded, since the specification does not say
    whether dispatch uses a snapshot of the list. -/
abbrev Reaction (Handler : Type u) (Tv : Type v) := Handler → Tv → List Tv

/-- Handlers that do nothing observable. -/
def Reaction.silent {Handler : Type u} {Tv : Type v} : Reaction Handler Tv := fun _ _ => []

section Binding

variable {Handler : Type u} {Tv : Type v} {Hv : Type w} {Err : Type x} {Store : Type y}

/-- `sendData payload`. -/
def Binding.send (b : Binding Handler Tv Hv Err Store) (payload : Tv) :
    List (Obs Handler Tv Hv Err) :=
  match b.cloneUp payload with
  | .ok value => [.up (.data value)]
  | .error e => [.cloneFailed .toHost e]

/-- One tile operation: the new store and what it emits. -/
def Binding.op (b : Binding Handler Tv Hv Err Store) (s : Store) :
    Op Handler Tv → Store × List (Obs Handler Tv Hv Err)
  | .addDataHandler h => (b.registry.add h s, [])
  | .removeDataHandler h => (b.registry.remove h s, [])
  | .listen => (s, [.up .ready])
  | .sendData payload => (s, b.send payload)

/-- One host payload reaching the binding: clone it once, then call each target with it. -/
def Binding.deliver (b : Binding Handler Tv Hv Err Store) (s : Store) (payload : Hv) :
    List (Obs Handler Tv Hv Err) :=
  match b.cloneDown payload with
  | .ok value => (b.registry.targets s).map (fun h => .call h value)
  | .error e => [.cloneFailed .toTile e]

/-- Follow each handler call by the `sendData` effects of its reaction. -/
def Binding.react (b : Binding Handler Tv Hv Err Store) (respond : Reaction Handler Tv) :
    List (Obs Handler Tv Hv Err) → List (Obs Handler Tv Hv Err)
  | [] => []
  | .call h value :: rest =>
      .call h value :: ((respond h value).flatMap b.send ++ b.react respond rest)
  | other :: rest => other :: b.react respond rest

def Binding.step (b : Binding Handler Tv Hv Err Store) (respond : Reaction Handler Tv)
    (s : Store) : Event Handler Tv Hv → Store × List (Obs Handler Tv Hv Err)
  | .op o => b.op s o
  | .deliver payload => (s, b.react respond (b.deliver s payload))

/-- Run a sequence of events at the binding. -/
def Binding.run (b : Binding Handler Tv Hv Err Store) (respond : Reaction Handler Tv) :
    Store → List (Event Handler Tv Hv) → Store × List (Obs Handler Tv Hv Err)
  | s, [] => (s, [])
  | s, e :: es =>
      let first := b.step respond s e
      let rest := b.run respond first.1 es
      (rest.1, first.2 ++ rest.2)

end Binding

/-- The payloads handed to handler `h`, in order. -/
def callsTo {Handler : Type u} {Tv : Type v} {Hv : Type w} {Err : Type x} [DecidableEq Handler]
    (h : Handler) : List (Obs Handler Tv Hv Err) → List Tv
  | [] => []
  | .call g value :: rest => if g = h then value :: callsTo h rest else callsTo h rest
  | _ :: rest => callsTo h rest

/-- The payloads the tile sent to the host, in order. -/
def sent {Handler : Type u} {Tv : Type v} {Hv : Type w} {Err : Type x} :
    List (Obs Handler Tv Hv Err) → List Hv
  | [] => []
  | .up (.data value) :: rest => value :: sent rest
  | _ :: rest => sent rest

/-! ## Host-side assumptions, stated as hypotheses -/

/-- A transport between host and binding, as a relation between the sent and the received
    sequence. The specification fixes none. -/
abbrev Channel (α : Type u) := List α → List α → Prop

/-- Everything arrives, once, in order. -/
def Channel.reliable {α : Type u} : Channel α := fun sent received => received = sent

/-- Some messages may be lost; the rest arrive in order. -/
def Channel.lossy {α : Type u} : Channel α := fun sent received => received.Sublist sent

/-- Everything arrives, once, in any order. -/
def Channel.reordering {α : Type u} : Channel α := fun sent received => received.Perm sent

/-- The host waits for the ready signal: every payload reaching the binding comes after a
    `listen`. The specification motivates `listen` this way but does not require it of hosts. -/
def ReadyFirst {Handler : Type u} {Tv : Type v} {Hv : Type w}
    (events : List (Event Handler Tv Hv)) : Prop :=
  ∀ before payload after, events = before ++ .deliver payload :: after → .op .listen ∈ before

/-! ## Web runtime guidance (non-normative)

The "Web Runtime Context Notes" describe one integration for web runtimes, as guidance only. A
message has an `action` and an optional `payload`. Whether the payload is cloned by
`postMessage`, which window or port carries it, and what a host does with other messages are
outside the note and this model. -/

namespace WebRuntime

def readyAction : String := "tiles-protocol-up-data-ready"
def upPayloadAction : String := "tiles-protocol-up-data-payload"
def downPayloadAction : String := "tiles-protocol-down-data-payload"

structure Message (Payload : Type v) where
  action : String
  payload : Option Payload
  deriving DecidableEq, Repr

/-- The message for a tile-to-host signal. `listen` sends no payload. -/
def encodeUp {Payload : Type v} : Up Payload → Message Payload
  | .ready => ⟨readyAction, none⟩
  | .data payload => ⟨upPayloadAction, some payload⟩

/-- The message for a host-to-tile payload. -/
def encodeDown {Payload : Type v} (payload : Payload) : Message Payload :=
  ⟨downPayloadAction, some payload⟩

/-- Read a message as a tile-to-host signal, if it has one of the two described shapes. -/
def decodeUp {Payload : Type v} (message : Message Payload) : Option (Up Payload) :=
  if message.action = readyAction then
    match message.payload with
    | none => some .ready
    | some _ => none
  else if message.action = upPayloadAction then
    message.payload.map .data
  else none

/-- Read a message as a host-to-tile payload, if it has the described shape. -/
def decodeDown {Payload : Type v} (message : Message Payload) : Option Payload :=
  if message.action = downPayloadAction then message.payload else none

end WebRuntime

end Silmaril.Semantics.WebTiles.Data
