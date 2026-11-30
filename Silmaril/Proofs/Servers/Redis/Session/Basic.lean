module

public import Silmaril.Servers.Redis.Session.Defs
import Silmaril.Servers.Redis.Syntax.Thms

public section

namespace Silmaril.Proofs.Servers.Redis.Session

open Silmaril.Servers Silmaril.Servers.Redis.Session

variable {Data DataCommand DataReply : Type}
variable (handle : Data → DataCommand → DataReply × Data)

private theorem core_name_disjoint (name : Redis.CommandName) :
    name.token ≠ "SELECT".toUTF8.data.toList ∧ name.token ≠ "PING".toUTF8.data.toList ∧
      name.token ≠ "ECHO".toUTF8.data.toList := by
  cases name <;> decide

theorem parse_core_of_parses {argv : List Redis.Bytes} {command : Redis.Command}
    (h : Redis.Syntax.Parses argv command) : parse argv = .ok (.data command) := by
  have accepted := (Redis.Syntax.parse_iff argv command).2 h
  obtain ⟨word, folded, rfl⟩ := h
  obtain ⟨notSelect, notPing, notEcho⟩ := core_name_disjoint command.name
  simp only [parse, folded, ite_eq_right notSelect, ite_eq_right notPing, ite_eq_right notEcho,
    accepted, Except.mapError, Except.map]

theorem init_wellFormed (initial : Data) {dbCount : Nat}
    (positive : 0 < dbCount) (bounded : dbCount ≤ 2147483647) :
    (ServerState.init dbCount initial).WellFormed := by
  refine ⟨positive, bounded, ?_, fun _ => positive⟩
  intro db
  by_cases h : db < dbCount <;> simp [ServerState.init, h]

theorem step_preserves_wellFormed {s : ServerState Data} (h : s.WellFormed)
    (req : Request DataCommand) : (stepWith handle s req).2.WellFormed := by
  obtain ⟨conn, command⟩ := req
  rcases h with ⟨positive, bounded, present, selected⟩
  have original : s.WellFormed := ⟨positive, bounded, present, selected⟩
  cases command with
  | select index =>
    simp only [stepWith]
    split
    · exact original
    next outside =>
      split
      · refine ⟨positive, bounded, present, ?_⟩
        intro client
        by_cases same : client = conn
        · have within : index.toInt.toNat < s.dbCount :=
            Nat.lt_of_not_ge (fun h => outside (Or.inr h))
          simpa [ServerState.select, same] using within
        · simpa [ServerState.select, same] using selected client
      · exact original
  | ping message => cases message <;> exact original
  | echo => exact original
  | data command =>
    cases hdb : s.databases (s.connections conn).db with
    | none => simpa [stepWith, hdb] using original
    | some data =>
      simp only [stepWith, hdb]
      refine ⟨positive, bounded, ?_, selected⟩
      intro db
      by_cases same : db = (s.connections conn).db
      · subst db
        simp [ServerState.write, selected conn]
      · simpa [ServerState.write, same] using present db

theorem step_ne_missingStore {s : ServerState Data} (h : s.WellFormed)
    (req : Request DataCommand) (db : Nat) :
    (stepWith handle s req).1 ≠ .error (.missingStore db) := by
  obtain ⟨conn, command⟩ := req
  cases command with
  | select index =>
    simp only [stepWith]
    split
    · simp
    next outside =>
      have within : index.toInt.toNat < s.dbCount :=
        Nat.lt_of_not_ge (fun h => outside (Or.inr h))
      rw [ite_eq_left ((h.2.2.1 _).2 within)]
      simp
  | ping message => cases message <;> simp [stepWith]
  | echo => simp [stepWith]
  | data command =>
    have present := (h.2.2.1 _).2 (h.2.2.2 conn)
    cases hdb : s.databases (s.connections conn).db with
    | none => simp [hdb] at present
    | some data => simp [stepWith, hdb]

theorem step_other_database (s : ServerState Data) (req : Request DataCommand) {db : Nat}
    (h : db ≠ (s.connections req.conn).db) :
    (stepWith handle s req).2.databases db = s.databases db := by
  obtain ⟨conn, command⟩ := req
  cases command with
  | select index => simp only [stepWith]; split <;> (try split) <;> rfl
  | ping message => cases message <;> rfl
  | echo => rfl
  | data command =>
    cases hdb : s.databases (s.connections conn).db <;> simp [stepWith, hdb, ServerState.write, h]

theorem step_other_connection (s : ServerState Data) (req : Request DataCommand) {conn : Nat}
    (h : conn ≠ req.conn) : (stepWith handle s req).2.connections conn = s.connections conn := by
  obtain ⟨actor, command⟩ := req
  cases command with
  | select index =>
    simp only [stepWith]
    split
    · rfl
    split <;> simp [ServerState.select, h]
  | ping message => cases message <;> rfl
  | echo => rfl
  | data command =>
    cases hdb : s.databases (s.connections actor).db <;> simp [stepWith, hdb, ServerState.write]

theorem step_select_preserves_databases (s : ServerState Data) (conn : Nat) (index : Int32) :
    (stepWith handle s ⟨conn, .select index⟩).2.databases = s.databases := by
  simp only [stepWith]; split <;> (try split) <;> rfl

theorem step_data_reply_local (s t : ServerState Data) (conn : Nat) (command : DataCommand)
    (hdb : (s.connections conn).db = (t.connections conn).db)
    (hdata : s.databases (s.connections conn).db = t.databases (t.connections conn).db) :
    (stepWith handle s ⟨conn, .data command⟩).1 =
      (stepWith handle t ⟨conn, .data command⟩).1 := by
  simp only [stepWith]
  rw [hdata, hdb]
  cases t.databases (t.connections conn).db <;> rfl

private theorem step_single_database (store : Redis.Store) (conn : Nat) (command : Redis.Command) :
    step (ServerState.init 1 store) ⟨conn, .data command⟩ =
      let result := Redis.step store command
      (.data result.1, ServerState.init 1 result.2) := by
  have write : ∀ next, (ServerState.init 1 store).write 0 next = ServerState.init 1 next := by
    intro next
    simp [ServerState.write, ServerState.init]
    funext db
    cases db <;> simp
  change
    (Reply.data (Redis.step store command).1,
      (ServerState.init 1 store).write 0 (Redis.step store command).2) = _
  rw [write]

theorem run_single_database (store : Redis.Store) (conn : Nat) (schedule : List (Nat × Redis.Command)) :
    run (ServerState.init 1 store) (schedule.map fun (id, command) => (id, ⟨conn, .data command⟩)) =
      let (log, final) := Redis.run store schedule
      (log.map (fun op => ⟨op.id, ⟨conn, .data op.req⟩, .data op.resp⟩), ServerState.init 1 final) := by
  induction schedule generalizing store with
  | nil => rfl
  | cons request rest ih =>
    obtain ⟨id, command⟩ := request
    simp [Redis.runSchedule, step_single_database, ih]

end Silmaril.Proofs.Servers.Redis.Session
