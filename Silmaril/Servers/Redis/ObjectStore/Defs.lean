module

public import Silmaril.Servers.Redis.Kv.Defs
public import Silmaril.Servers.ObjectStore.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.ObjectStoreBridge

open Silmaril.Servers.State

abbrev Request := ObjectStore.Request Bytes
abbrev Response := ObjectStore.Response Bytes

/-- Restrict the byte KV store to one key. An absent object gives the empty Redis store. -/
def store (key : Key) (contents : Option Bytes) : Kv.Store :=
  fun k => if k = key then contents else none

def operation (key : Key) : Request → Kv.Operation
  | .get => .read key
  | .put value => .put key value
  | .delete => .remove key

def command (key : Key) (req : Request) : Redis.Command :=
  (operation key req).command

/-- Admit GET, plain SET and singleton DEL at the selected key. -/
def projectCommand (key : Key) : Redis.Command → Option Request
  | .get k => if k = key then some .get else none
  | .set k value => if k = key then some (.put value) else none
  | .del k [] => if k = key then some .delete else none
  | _ => none

/-- GET retains absence and the exact bytes. SET's OK and either singleton DEL count
become acknowledgements. The history adapter uses this map on replies to admitted commands. -/
def projectReply : Redis.Reply → Option Response
  | .null => some (.value none)
  | .bulk bytes => some (.value (some bytes))
  | .ok | .integer 0 | .integer 1 => some .ack
  | _ => none

def projectOp (key : Key) (op : Op Redis.Command Redis.Reply) : Option (Op Request Response) := do
  let req ← projectCommand key op.req
  let resp ← projectReply op.resp
  return ⟨op.id, req, resp⟩

/-- Admission is argument-sensitive, including the key and singleton DEL arity. -/
def AtKey (key : Key) (history : Redis.History) : Prop :=
  ∀ inv ∈ history, ∃ req, command key req = inv.command

/-- Object events carry the original Redis invocation and return positions, which may have
gaps. The unpositioned history exposes their order, occurrence IDs, requests and replies. -/
abbrev Events := List (Nat × Ev Request Response)

def Events.history (events : Events) : ObjectStore.History Bytes :=
  events.map Prod.snd

/-- Exact call and return correspondence for a completed Redis execution. Replies come from
the execution log by occurrence ID, independently of the order in which the replies appear. -/
structure Observes (key : Key) (input : Redis.History) (outcome : Redis.Observation)
    (events : Events) : Prop where
  ordered : events.Pairwise (fun a b => a.1 < b.1)
  call : ∀ pos id req, (pos, .call id req) ∈ events ↔
    ∃ inv ∈ input, inv.invoked = pos ∧ inv.id = id ∧ inv.command = command key req
  ret : ∀ pos id resp, (pos, .ret id resp) ∈ events ↔
    ∃ inv ∈ input, inv.returned = pos ∧ inv.id = id ∧
      ∃ op ∈ outcome.1, op.id = id ∧ projectReply op.resp = some resp

/-- An acknowledged PUT of one byte, followed by a GET reporting absence. -/
def staleEvents : Events :=
  [(0, .call 0 (.put [255])), (1, .ret 0 .ack), (2, .call 1 .get), (3, .ret 1 (.value none))]

end Silmaril.Servers.Redis.ObjectStoreBridge
