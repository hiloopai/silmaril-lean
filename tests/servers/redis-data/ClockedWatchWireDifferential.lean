module

import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser
import Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2.Defs
meta import Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire.Resp2.Defs

open Lean
open Silmaril.Servers.Redis
open Silmaril.Servers.Redis.ClockedTransaction.Watch.Wire

private structure SlotInput where
  id : Nat
  invoked : Nat
  returned : Nat
  deriving FromJson

private structure ClientInput where
  client : Nat
  input : List Nat
  slots : List SlotInput
  replies : List (Nat × List Nat)
  deriving FromJson

private structure Fixture where
  clients : List ClientInput
  choices : List Nat
  deriving FromJson

private def octets (bytes : List Nat) : Bytes := bytes.map UInt8.ofNat

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a captured WATCH fixture path")
  let .ok (fixture : Fixture) := (Json.parse (← IO.FS.readFile path)).bind fromJson?
    | throw (IO.userError "invalid captured WATCH fixture")
  let clients : List ClientLog := fixture.clients.map fun c =>
    ⟨c.client, octets c.input, c.slots.map fun s => ⟨s.id, s.invoked, s.returned⟩⟩
  let replies : Resp2.Transcript := fixture.clients.map fun c =>
    (c.client, c.replies.map fun (id, bytes) => (id, octets bytes))
  let schedule := fixture.choices.map ClockedSession.Event.call
  let initial := ClockedSession.Server.empty ⟨0, by decide⟩
  match Resp2.checkWire Data.Limits.default initial clients schedule replies with
  | .error reason => throw (IO.userError s!"captured RESP2 replay failed with {repr reason}")
  | .ok (observations, _) => IO.println s!"Checked {observations.length} captured frames"
