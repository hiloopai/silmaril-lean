module

public import Silmaril.Formats.WebTiles.Data.Defs
import Silmaril.Semantics.WebTiles.Data.Thms

/-!
# Tiles Protocol: Data Passing — checked examples

Each `example` is decided by the kernel on concrete DRISL payloads. They follow the source's
example: a tile imports the module, adds a handler that greets `payload.name` and answers
`{ response: 'How do you do?' }`, then calls `listen`. The `alert` side effects are not modelled.
-/

@[expose] public section

namespace Silmaril.Formats.WebTiles.Data.Examples

open Silmaril.Formats
open Silmaril.Formats.Dasl.Masl
open Silmaril.Semantics.WebTiles.Data
open Silmaril.Formats.WebTiles.Data

def str (text : String) : Payload := .scalar (.data (.string text))
def lnk (cid : Dasl.Masl.Cid) : Payload := .scalar (.link cid)
def objTail : List (String × Payload) → RawSyn String Dasl.Masl.Scalar .obj
  | [] => .objNil
  | (key, value) :: rest => .objCons key value (objTail rest)
def obj (entries : List (String × Payload)) : Payload := .map (objTail entries)

def drislCid : Dasl.Masl.Cid := ⟨[1, 0x71, 0x12, 2, 0x01, 0x02], by decide⟩

def field (payload : Payload) (name : String) : Option String :=
  (objectEntries payload).bind fun entries => (member entries name).bind string?

/-- A comparable summary of an observation: which handler got which `name`, which `response`
    went up, or which clone failed. -/
inductive Shape where
  | ready
  | data (response : Option String)
  | call (handler : String) (name : Option String)
  | failed (direction : Direction)
  deriving DecidableEq, Repr

def shape : Obs String Payload Payload CloneError → Shape
  | .up .ready => .ready
  | .up (.data payload) => .data (field payload "response")
  | .call handler payload => .call handler (field payload "name")
  | .cloneFailed direction _ => .failed direction

def greeting : Payload := obj [("name", str "Robin")]
def answer : Payload := obj [("response", str "How do you do?")]
def linked : Payload := obj [("name", str "Robin"), ("avatar", lnk drislCid)]

/-- The example's handler: whatever arrives, answer. -/
def greeter : Reaction String Payload := fun _ _ => [answer]

def setBinding := binding (Registry.set String) transparentClone

def shapes {Store : Type} (b : Binding String Payload Payload CloneError Store) (s : Store)
    (respond : Reaction String Payload) (events : List (Event String Payload Payload)) :
    List Shape :=
  (b.run respond s events).2.map shape

/-! ## Acquisition -/

def acquireAt (path : String) : Acquire Unit := fun p => if p = path then some () else none

/-- The `catch` branch: no module, no events. -/
example : (startup (Module := Unit) (fun _ => none) "greeter").isNone = true := by decide +kernel

/-- A context serving the module at its well-known path. -/
example : (startup (acquireAt modulePath) "greeter").map (·.2.length) = some 2 := by
  decide +kernel

/-- The module is not found at any other path. -/
example : (startup (acquireAt "/.well-known/web-tiles/data.mjs") "greeter").isNone = true := by
  decide +kernel

/-! ## The source example, end to end -/

def started : List (Event String Payload Payload) :=
  [.op (.addDataHandler "greeter"), .op .listen]

example : (startup (acquireAt modulePath) "greeter").map (·.2.length) = some started.length := by
  decide +kernel

/-- Ready, then the handler receives the clone of `{ name: 'Robin' }`, then its answer goes up. -/
example :
    shapes setBinding [] greeter (started ++ [.deliver greeting]) =
      [.ready, .call "greeter" (some "Robin"), .data (some "How do you do?")] := by
  decide +kernel

/-- The answer the host receives is the clone of `answer`. -/
example :
    (sent (setBinding.run greeter [] (started ++ [.deliver greeting])).2).map
        (field · "response") = [some "How do you do?"] := by
  decide +kernel

/-! ## Ordering against registration -/

/-- A payload reaching the binding before any handler is registered calls nothing: the model
    neither buffers nor replays it. A host that waits for `listen` avoids this. -/
example :
    shapes setBinding [] greeter (.deliver greeting :: started) = [.ready] := by
  decide +kernel

/-- After `removeDataHandler`, a payload calls nothing. -/
example :
    shapes setBinding [] greeter
        (started ++ [.op (.removeDataHandler "greeter"), .deliver greeting]) = [.ready] := by
  decide +kernel

/-- Removing a handler that was never added changes nothing. -/
example :
    shapes setBinding [] greeter
        (started ++ [.op (.removeDataHandler "other"), .deliver greeting]) =
      [.ready, .call "greeter" (some "Robin"), .data (some "How do you do?")] := by
  decide +kernel

/-! ## Choices the specification leaves open -/

/-- Adding the same handler twice: one call with a set-like registry ... -/
example :
    shapes setBinding [] Reaction.silent
        ([.op (.addDataHandler "greeter"), .op (.addDataHandler "greeter"), .deliver greeting]) =
      [.call "greeter" (some "Robin")] := by
  decide +kernel

/-- ... and two with a registry that keeps duplicates. Both are lawful. -/
example :
    shapes (binding (Registry.multi String) transparentClone) [] Reaction.silent
        ([.op (.addDataHandler "greeter"), .op (.addDataHandler "greeter"), .deliver greeting]) =
      [.call "greeter" (some "Robin"), .call "greeter" (some "Robin")] := by
  decide +kernel

/-- Two handlers, called in registration order ... -/
example :
    shapes setBinding [] Reaction.silent
        ([.op (.addDataHandler "a"), .op (.addDataHandler "b"), .deliver greeting]) =
      [.call "a" (some "Robin"), .call "b" (some "Robin")] := by
  decide +kernel

/-- ... or in the reverse order. Both are lawful. -/
example :
    shapes (binding (Registry.newestFirst String) transparentClone) [] Reaction.silent
        ([.op (.addDataHandler "a"), .op (.addDataHandler "b"), .deliver greeting]) =
      [.call "b" (some "Robin"), .call "a" (some "Robin")] := by
  decide +kernel

/-! ## Cloning as a parameter -/

/-- A context that carries CID links delivers the payload ... -/
example :
    shapes setBinding [] Reaction.silent (started ++ [.deliver linked]) =
      [.ready, .call "greeter" (some "Robin")] := by
  decide +kernel

/-- ... and one that cannot clone them reports the failure and calls no handler. -/
example :
    shapes (binding (Registry.set String) linkFreeClone) [] Reaction.silent
        (started ++ [.deliver linked]) = [.ready, .failed .toTile] := by
  decide +kernel

/-- The same choice applies to `sendData`. -/
example :
    shapes (binding (Registry.set String) linkFreeClone) [] Reaction.silent
        [.op (.sendData linked), .op (.sendData answer)] =
      [.failed .toHost, .data (some "How do you do?")] := by
  decide +kernel

/-! ## Theorems at this instance -/

example : (Registry.set String).Lawful := set_lawful String

/-- Over a reliable channel, a handler registered once sees the sent payloads in order. -/
example (sentSeq received : List Payload) (h : Channel.reliable sentSeq received) :
    callsTo "greeter" (setBinding.run greeter ["greeter"] (received.map .deliver)).2 = sentSeq := by
  simpa using callsTo_reliable setBinding greeter "greeter" ["greeter"] sentSeq received id h
    (fun _ _ => rfl) (by decide)

/-! ## Web runtime guidance -/

example : WebRuntime.encodeUp (Payload := Payload) .ready =
    ⟨"tiles-protocol-up-data-ready", none⟩ := rfl
example : (WebRuntime.encodeUp (.data answer)).action = "tiles-protocol-up-data-payload" := rfl
example : (WebRuntime.encodeDown greeting).action = "tiles-protocol-down-data-payload" := rfl
example : (WebRuntime.decodeDown (WebRuntime.encodeDown greeting)).map (field · "name") =
    some (some "Robin") := by
  rw [decodeDown_encodeDown]; rfl
/-- A ready message carrying a payload is not one of the described shapes. -/
example :
    (WebRuntime.decodeUp (⟨WebRuntime.readyAction, some answer⟩ : WebRuntime.Message Payload)).isNone =
      true := by
  decide +kernel

end Silmaril.Formats.WebTiles.Data.Examples
