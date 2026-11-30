module

public import Silmaril.Servers.Redis.TimedSession.Defs
import Silmaril.Proofs.Servers.Redis.TimedSession.Basic

public section

namespace Silmaril.Servers.Redis.TimedSession

/-- A client command, including lookup expiry, cannot change another DB. -/
theorem command_other_database (s : Server) (req : Request) {db : Nat}
    (h : db ≠ (s.session.connections req.conn).db) :
    (s.command req).2.database db = s.database db :=
  Proofs.Servers.Redis.TimedSession.command_other_database s req h

/-- Data replies are determined by the selected DB at the shared snapshot. -/
theorem command_data_reply_local (s t : Server) (conn : Nat) (cmd : Lifetime.Expiry.Command)
    (hclock : s.now = t.now) (hdb : (s.session.connections conn).db = (t.session.connections conn).db)
    (hentries : s.session.databases (s.session.connections conn).db =
      t.session.databases (t.session.connections conn).db) :
    (s.command ⟨conn, .data cmd⟩).1 = (t.command ⟨conn, .data cmd⟩).1 :=
  Proofs.Servers.Redis.TimedSession.command_data_reply_local s t conn cmd hclock hdb hentries

/-- An environment sweep uses its own DB argument independently of client selections. -/
theorem sweep_other_database (s : Server) (target : Nat) (key : Key) {db : Nat}
    (h : db ≠ target) : (s.sweep target key).database db = s.database db :=
  Proofs.Servers.Redis.TimedSession.sweep_other_database s target key h

/-- Each event either projects to the corresponding Lifetime step or leaves the
entire DB view, including its clock, unchanged. -/
theorem database_step (s : Server) (db : Nat) (event : Event) :
    match event.forDatabase s db with
    | none => (step s event).2.database db = s.database db
    | some localEvent =>
      let (reply, next) := step s event
      (dataReply reply, next.database db) = DatabaseEvent.step (s.database db) localEvent :=
  Proofs.Servers.Redis.TimedSession.database_step s db event

/-- Replay one DB from the same initial snapshot. All clock readings are retained,
and command routing uses each client's selection at dispatch time. The projected
trace preserves occurrence IDs, local replies and the final retained entries. -/
theorem run_database (s : Server) (db : Nat) (schedule : List (Nat × Event)) :
    let (log, final) := run s schedule
    (databaseLog db s log, final.database db) =
      Redis.runSchedule DatabaseEvent.step (s.database db) (databaseSchedule db s schedule) :=
  Proofs.Servers.Redis.TimedSession.run_database s db schedule

/-- A single lifted core command preserves the deadline-free embedding. -/
theorem command_ofSession (now : Lifetime.Millis) (s : Session.ServerState Store)
    (req : Request) (core : Session.Request Command)
    (h : (Event.request req).toSession = some core) :
    (Server.ofSession now s).command req =
      let result := Session.step s core
      (liftReply result.1, Server.ofSession now result.2) :=
  Proofs.Servers.Redis.TimedSession.command_ofSession now s req core h

/-- From a deadline-free session, the core fragment has the Session requests,
replies and final state after erasing time. Clock events and active attempts may
still be interleaved with those requests. -/
theorem run_no_expiry (s : Session.ServerState Store) (now : Lifetime.Millis)
    (schedule : List (Nat × Event)) (h : ∀ item ∈ schedule, item.2.NoExpiry) :
    let (log, final) := run (Server.ofSession now s) schedule
    let (sessionTrace, sessionFinal) := Session.run s
      (schedule.filterMap fun (id, event) => event.toSession.map fun req => (id, req))
    sessionLog log = sessionTrace.map (fun op => ⟨op.id, op.req, liftReply op.resp⟩) ∧
      final = Server.ofSession final.now sessionFinal :=
  Proofs.Servers.Redis.TimedSession.run_no_expiry s now schedule h

end Silmaril.Servers.Redis.TimedSession
