module

public import Silmaril.Servers.Redis.TimedSession.Defs
import Silmaril.Servers.Redis.Session.Thms
import Silmaril.Servers.Redis.Lifetime.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.TimedSession

open Silmaril.Servers.Redis hiding step run Reply
open Silmaril.Servers.Redis.TimedSession

private theorem applyExpiry_now (data : Lifetime.Database) (key : Key) (deadline : Int)
    (allows : Option Lifetime.Millis → Bool) :
    (data.applyExpiry key deadline allows).2.now = data.now := by
  unfold Lifetime.Database.applyExpiry
  split
  · dsimp only
    split
    · rfl
    · split <;> rfl
  · rfl

private theorem query_now (data : Lifetime.Database) (query : Lifetime.Expiry.Query) (key : Key) :
    (query.step data key).2.now = data.now := by
  cases query <;> rfl

private theorem expiry_now (data : Lifetime.Database) (cmd : Lifetime.Expiry.Command) :
    (Lifetime.Expiry.step data cmd).2.now = data.now := by
  cases cmd with
  | core cmd => exact Lifetime.step_now data (.core cmd)
  | persist key => exact Lifetime.step_now data (.persist key)
  | query query key => exact query_now data query key
  | setExpiry setter key argument options =>
    simp only [Lifetime.Expiry.step]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · exact applyExpiry_now data key _ _

theorem command_other_database (s : Server) (req : Request) {db : Nat}
    (h : db ≠ (s.session.connections req.conn).db) :
    (s.command req).2.database db = s.database db := by
  unfold Server.database Server.command
  rw [Session.step_other_database _ s.session req h]

theorem command_data_reply_local (s t : Server) (conn : Nat) (cmd : Lifetime.Expiry.Command)
    (hclock : s.now = t.now) (hdb : (s.session.connections conn).db = (t.session.connections conn).db)
    (hentries : s.session.databases (s.session.connections conn).db =
      t.session.databases (t.session.connections conn).db) :
    (s.command ⟨conn, .data cmd⟩).1 = (t.command ⟨conn, .data cmd⟩).1 := by
  simp only [Server.command, hclock]
  exact Session.step_data_reply_local _ s.session t.session conn cmd hdb hentries

theorem sweep_other_database (s : Server) (target : Nat) (key : Key) {db : Nat}
    (h : db ≠ target) : (s.sweep target key).database db = s.database db := by
  unfold Server.sweep
  split
  · rfl
  · simp [Server.database, Session.ServerState.write, h]

private theorem database_advance (s : Server) (db : Nat) (now : Lifetime.Millis) :
    (s.advance now).database db = (s.database db).map (·.advance now) := by
  cases h : s.session.databases db <;>
    simp [Server.database, Server.advance, Lifetime.Database.advance, Lifetime.Database.ofStore, h]
  split <;> rfl

private theorem database_sweep (s : Server) (db : Nat) (key : Key) :
    (s.sweep db key).database db = (s.database db).map (·.cleanup .active key) := by
  cases h : s.session.databases db <;>
    simp [Server.sweep, Server.database, h, Session.ServerState.write,
      Lifetime.Database.cleanup, Lifetime.Database.write]

private theorem database_data (s : Server) (conn : Nat) (cmd : Lifetime.Expiry.Command) :
    let db := (s.session.connections conn).db
    let (reply, next) := step s (.request ⟨conn, .data cmd⟩)
    (dataReply reply, next.database db) = DatabaseEvent.step (s.database db) (.command cmd) := by
  cases h : s.session.databases (s.session.connections conn).db with
  | none => simp [step, Server.command, Session.stepWith, Server.database, DatabaseEvent.step, h,
      dataReply]
  | some entries =>
    cases hs : Lifetime.Expiry.step ⟨s.now, entries⟩ cmd with
    | mk reply next =>
      have clock : next.now = s.now := by
        simpa only [hs] using expiry_now ⟨s.now, entries⟩ cmd
      cases next
      simp [step, Server.command, Session.stepWith, Server.database, DatabaseEvent.step, h,
        hs, dataReply, Session.ServerState.write]
      exact clock.symm

private theorem database_control (s : Server) (conn : Nat) (db : Nat)
    (command : Session.Command Lifetime.Expiry.Command)
    (h : ∀ cmd, command ≠ .data cmd) :
    (s.command ⟨conn, command⟩).2.database db = s.database db := by
  cases command with
  | select index =>
    unfold Server.database Server.command
    rw [Session.step_select_preserves_databases]
  | ping message => cases message <;> rfl
  | echo => rfl
  | data cmd => exact False.elim (h cmd rfl)

theorem database_step (s : Server) (db : Nat) (event : Event) :
    match event.forDatabase s db with
    | none => (step s event).2.database db = s.database db
    | some localEvent =>
      let (reply, next) := step s event
      (dataReply reply, next.database db) = DatabaseEvent.step (s.database db) localEvent := by
  cases event with
  | advance now =>
    exact congrArg (fun data => (none, data)) (database_advance s db now)
  | sweep target key =>
    by_cases h : db = target
    · subst db
      simpa [Event.forDatabase, step, dataReply, DatabaseEvent.step] using database_sweep s target key
    · simpa [Event.forDatabase, h, step] using sweep_other_database s target key h
  | request req =>
    rcases req with ⟨conn, command⟩
    cases command with
    | data cmd =>
      by_cases h : db = (s.session.connections conn).db
      · subst db
        simpa [Event.forDatabase] using database_data s conn cmd
      · simpa [Event.forDatabase, h, step] using
          command_other_database s ⟨conn, .data cmd⟩ h
    | select index =>
      exact database_control s conn db (.select index) (by intro cmd; simp)
    | ping message =>
      exact database_control s conn db (.ping message) (by intro cmd; simp)
    | echo message =>
      exact database_control s conn db (.echo message) (by intro cmd; simp)

theorem run_database (s : Server) (db : Nat) (schedule : List (Nat × Event)) :
    let (log, final) := run s schedule
    (databaseLog db s log, final.database db) =
      runSchedule DatabaseEvent.step (s.database db) (databaseSchedule db s schedule) := by
  induction schedule generalizing s with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨id, event⟩
    have stepEq := database_step s db event
    cases h : event.forDatabase s db with
    | none =>
      simp only [h] at stepEq
      simpa [runSchedule, databaseLog, databaseSchedule, databaseOp, h, stepEq] using
        ih (step s event).2
    | some localEvent =>
      simp only [h] at stepEq
      have replyEq := congrArg Prod.fst stepEq
      have nextEq := congrArg Prod.snd stepEq
      simp [runSchedule, databaseLog, databaseSchedule, databaseOp, h,
        ← replyEq, ← nextEq, ← ih (step s event).2]

private theorem sweep_ofSession (now : Lifetime.Millis) (s : Session.ServerState Store)
    (db : Nat) (key : Key) : (Server.ofSession now s).sweep db key = Server.ofSession now s := by
  unfold Server.sweep Server.database
  cases h : s.databases db with
  | none => simp [Server.ofSession, h]
  | some store =>
    have cleanup :
        ((Lifetime.Database.ofStore now store).cleanup .active key).entries =
          (Lifetime.Database.ofStore now store).entries := by
      funext k
      by_cases hk : k = key
      · subst k
        cases hs : store key <;>
          simp [Lifetime.Database.cleanup, Lifetime.Database.write, Lifetime.Database.ofStore,
            Lifetime.Entry.expired, hs]
      · simp [Lifetime.Database.cleanup, Lifetime.Database.write, hk]
    simp [Server.ofSession, h, Session.ServerState.write]
    funext other
    by_cases ho : other = db
    · subst other
      simp only [h, Option.map_some, ite_true]
      exact congrArg some cleanup
    · simp [ho]

theorem command_ofSession (now : Lifetime.Millis) (s : Session.ServerState Store)
    (req : Request) (core : Session.Request Command)
    (h : (Event.request req).toSession = some core) :
    (Server.ofSession now s).command req =
      let result := Session.step s core
      (liftReply result.1, Server.ofSession now result.2) := by
  rcases req with ⟨conn, command⟩
  cases command with
  | select index =>
    simp [Event.toSession] at h
    subst core
    simp [Server.command, Server.ofSession, Session.stepWith, Session.ServerState.select]
    split
    · exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
  | ping message =>
    simp [Event.toSession] at h
    subst core
    cases message <;> rfl
  | echo message =>
    simp [Event.toSession] at h
    subst core
    rfl
  | data cmd =>
    cases cmd with
    | core cmd =>
      simp [Event.toSession] at h
      subst core
      cases hd : s.databases (s.connections conn).db with
      | none => simp [Server.command, Server.ofSession, Session.stepWith, hd, liftReply]
      | some store =>
        have hc : Lifetime.step ⟨now, (Lifetime.Database.ofStore now store).entries⟩ (.core cmd) =
            (Lifetime.Reply.ofCore (Silmaril.Servers.Redis.step store cmd).1,
              Lifetime.Database.ofStore now (Silmaril.Servers.Redis.step store cmd).2) :=
          Lifetime.step_core_ofStore now store cmd
        simp [Server.command, Server.ofSession, Session.stepWith, hd, liftReply,
          Lifetime.Expiry.step, hc, Session.ServerState.write]
        funext db
        split <;> simp_all
    | setExpiry | query | persist => simp [Event.toSession] at h

private theorem untimed_step (now : Lifetime.Millis) (s : Session.ServerState Store)
    (event : Event) (h : event.NoExpiry) :
    let start := Server.ofSession now s
    let (reply, next) := step start event
    match event.toSession with
    | none => reply = none ∧ ∃ t, next = Server.ofSession t s
    | some req =>
      let (sessionReply, sessionNext) := Session.step s req
      reply = some (liftReply sessionReply) ∧ ∃ t, next = Server.ofSession t sessionNext := by
  cases event with
  | advance t => exact ⟨rfl, _, rfl⟩
  | sweep db key =>
    have hs := sweep_ofSession now s db key
    exact ⟨rfl, now, hs⟩
  | request req =>
    have hr : ∃ core, (Event.request req).toSession = some core := by
      rcases req with ⟨conn, command⟩
      cases command with
      | select | ping | echo => exact ⟨_, rfl⟩
      | data cmd =>
        cases cmd with
        | core => exact ⟨_, rfl⟩
        | setExpiry | query | persist => exact False.elim h
    obtain ⟨req', hr⟩ := hr
    simp only [hr]
    have commandEq := command_ofSession now s req req' hr
    simp only [step, commandEq]
    exact ⟨trivial, now, rfl⟩

theorem run_no_expiry (s : Session.ServerState Store) (now : Lifetime.Millis)
    (schedule : List (Nat × Event)) (h : ∀ item ∈ schedule, item.2.NoExpiry) :
    let (log, final) := run (Server.ofSession now s) schedule
    let (sessionTrace, sessionFinal) := Session.run s
      (schedule.filterMap fun (id, event) => event.toSession.map fun req => (id, req))
    sessionLog log = sessionTrace.map (fun op => ⟨op.id, op.req, liftReply op.resp⟩) ∧
      final = Server.ofSession final.now sessionFinal := by
  induction schedule generalizing now s with
  | nil => exact ⟨rfl, rfl⟩
  | cons head rest ih =>
    rcases head with ⟨id, event⟩
    have stepEq := untimed_step now s event (h _ (List.mem_cons_self))
    have tailCore : ∀ item ∈ rest, item.2.NoExpiry := fun item hm =>
      h item (List.mem_cons_of_mem _ hm)
    cases he : event.toSession with
    | none =>
      simp only [he] at stepEq
      obtain ⟨t, ht⟩ := stepEq.2
      simpa [runSchedule, sessionLog, he, stepEq.1, ht] using ih s t tailCore
    | some req =>
      simp only [he] at stepEq
      obtain ⟨t, ht⟩ := stepEq.2
      have tail := ih (Session.step s req).2 t tailCore
      simpa [runSchedule, sessionLog, he, stepEq.1, ht] using tail

end Silmaril.Proofs.Servers.Redis.TimedSession
