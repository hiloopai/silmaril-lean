module

public import Silmaril.Servers.Redis.Session.Defs
public import Silmaril.Servers.Redis.Lifetime.Expiry.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.TimedSession

/-! Decoded commands on a standalone primary. The supplied schedule orders
commands, clock readings and active expiry attempts. Each command uses the
current global snapshot. -/

abbrev Entries := Key → Option Lifetime.Entry
abbrev Request := Session.Request Lifetime.Expiry.Command
abbrev Reply := Session.Reply Lifetime.Expiry.Reply

structure Server where
  now : Lifetime.Millis
  session : Session.ServerState Entries

/-- Add a clock and embed a session with no key deadlines. -/
def Server.ofSession (now : Lifetime.Millis) (session : Session.ServerState Store) : Server :=
  ⟨now, {
    dbCount := session.dbCount
    databases := fun db => (session.databases db).map fun store =>
      (Lifetime.Database.ofStore now store).entries
    connections := session.connections }⟩

/-- Take the retained entries of one database at the current shared snapshot. -/
def Server.database (s : Server) (db : Nat) : Option Lifetime.Database :=
  (s.session.databases db).map fun entries => ⟨s.now, entries⟩

/-- Session routes the command. Only the selected store goes to the lifetime handler. -/
def Server.command (s : Server) (req : Request) : Reply × Server :=
  let (reply, session) := Session.stepWith (fun entries command =>
    let (reply, next) := Lifetime.Expiry.step ⟨s.now, entries⟩ command
    (reply, next.entries)) s.session req
  (reply, { s with session })

/-- Apply Lifetime's clock policy without visiting any database. -/
def Server.advance (s : Server) (now : Lifetime.Millis) : Server :=
  let clock := (Lifetime.Database.ofStore s.now Store.empty).advance now
  { s with now := clock.now }

/-- Attempt active cleanup of one supplied key in one supplied DB. Repeating
this event represents multiple attempts. A missing DB, missing key or persistent
key admits a no-op. -/
def Server.sweep (s : Server) (db : Nat) (key : Key) : Server :=
  match s.database db with
  | none => s
  | some data =>
    { s with session := s.session.write db (data.cleanup .active key).entries }

inductive Event where
  | request (req : Request)
  | advance (now : Lifetime.Millis)
  | sweep (db : Nat) (key : Key)
  deriving DecidableEq, Repr

/-- Clock events and active attempts have no client reply. The trace still
records their occurrence IDs and positions. -/
def step (s : Server) : Event → Option Reply × Server
  | .request req => let (reply, next) := s.command req; (some reply, next)
  | .advance now => (none, s.advance now)
  | .sweep db key => (none, s.sweep db key)

abbrev run := Redis.runSchedule step

inductive DatabaseEvent where
  | command (command : Lifetime.Expiry.Command)
  | advance (now : Lifetime.Millis)
  | sweep (key : Key)
  deriving DecidableEq, Repr

/-- Run just the Lifetime handler, clock and active cleanup on a single DB.
The option preserves the meaning of a missing store in a partial session. -/
def DatabaseEvent.step (data : Option Lifetime.Database) :
    DatabaseEvent → Option Lifetime.Expiry.Reply × Option Lifetime.Database
  | .command cmd =>
    match data with
    | none => (none, none)
    | some data =>
      let (reply, next) := Lifetime.Expiry.step data cmd
      (some reply, some next)
  | .advance now => (none, data.map (·.advance now))
  | .sweep key => (none, data.map (·.cleanup .active key))

/-- Project using the selection at the time of dispatch. Every DB sees
every global clock reading, including readings between its own commands. -/
def Event.forDatabase (s : Server) (db : Nat) : Event → Option DatabaseEvent
  | .request ⟨conn, .data command⟩ =>
    if db = (s.session.connections conn).db then some (.command command) else none
  | .advance now => some (.advance now)
  | .sweep target key => if db = target then some (.sweep key) else none
  | _ => none

def databaseSchedule (db : Nat) : Server → List (Nat × Event) → List (Nat × DatabaseEvent)
  | _, [] => []
  | s, (id, event) :: rest =>
    let tail := databaseSchedule db (step s event).2 rest
    match event.forDatabase s db with
    | none => tail
    | some localEvent => (id, localEvent) :: tail

def dataReply : Option Reply → Option Lifetime.Expiry.Reply
  | some (.data reply) => some reply
  | _ => none

/-- Retain exactly the global observations replayed by one Lifetime database.
For a missing store, the Session-level routing error stays in the global log. -/
def databaseOp (db : Nat) (s : Server) (op : State.Op Event (Option Reply)) :
    Option (State.Op DatabaseEvent (Option Lifetime.Expiry.Reply)) :=
  (op.req.forDatabase s db).map fun event => ⟨op.id, event, dataReply op.resp⟩

def databaseLog (db : Nat) : Server → List (State.Op Event (Option Reply)) →
    List (State.Op DatabaseEvent (Option Lifetime.Expiry.Reply))
  | _, [] => []
  | s, op :: rest =>
    let tail := databaseLog db (step s op.req).2 rest
    match databaseOp db s op with
    | none => tail
    | some obs => obs :: tail

/-- No command in this fragment can assign or inspect deadlines. -/
def Event.NoExpiry : Event → Prop
  | .request ⟨_, .data command⟩ =>
    match command with
    | .core _ => True
    | _ => False
  | _ => True

/-- Erase timing events. On the no-expiry fragment this keeps every request. -/
def Event.toSession : Event → Option (Session.Request Redis.Command)
  | .request ⟨conn, .select index⟩ => some ⟨conn, .select index⟩
  | .request ⟨conn, .ping message⟩ => some ⟨conn, .ping message⟩
  | .request ⟨conn, .echo message⟩ => some ⟨conn, .echo message⟩
  | .request ⟨conn, .data (.core command)⟩ => some ⟨conn, .data command⟩
  | _ => none

def liftReply : Session.Reply Redis.Reply → Reply
  | .ok => .ok
  | .pong => .pong
  | .bulk bytes => .bulk bytes
  | .error error => .error error
  | .data reply => .data (.ok (Lifetime.Reply.ofCore reply))

/-- Retain the replies and occurrence IDs of client requests in the core fragment. -/
def sessionLog (log : List (State.Op Event (Option Reply))) :
    List (State.Op (Session.Request Redis.Command) Reply) :=
  log.filterMap fun op => do
    let req ← op.req.toSession
    let reply ← op.resp
    return ⟨op.id, req, reply⟩

end Silmaril.Servers.Redis.TimedSession
