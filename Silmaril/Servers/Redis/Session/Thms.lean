module

public import Silmaril.Servers.Redis.Session.Defs
import Silmaril.Proofs.Servers.Redis.Session.Basic

public section

namespace Silmaril.Servers.Redis.Session

variable {Data DataCommand DataReply : Type}
variable (handle : Data → DataCommand → DataReply × Data)

/-- Every argv in the existing core grammar is accepted as the same data command. -/
theorem parse_core_of_parses {argv : List Bytes} {command : Redis.Command}
    (h : Syntax.Parses argv command) : parse argv = .ok (.data command) :=
  Proofs.Servers.Redis.Session.parse_core_of_parses h

theorem init_wellFormed (initial : Data) {dbCount : Nat}
    (positive : 0 < dbCount) (bounded : dbCount ≤ 2147483647) :
    (ServerState.init dbCount initial).WellFormed :=
  Proofs.Servers.Redis.Session.init_wellFormed initial positive bounded

theorem step_preserves_wellFormed {s : ServerState Data} (h : s.WellFormed)
    (req : Request DataCommand) : (stepWith handle s req).2.WellFormed :=
  Proofs.Servers.Redis.Session.step_preserves_wellFormed handle h req

theorem step_ne_missingStore {s : ServerState Data} (h : s.WellFormed)
    (req : Request DataCommand) (db : Nat) :
    (stepWith handle s req).1 ≠ .error (.missingStore db) :=
  Proofs.Servers.Redis.Session.step_ne_missingStore handle h req db

/-- A step leaves every database other than the actor's currently selected one intact. -/
theorem step_other_database (s : ServerState Data) (req : Request DataCommand) {db : Nat}
    (h : db ≠ (s.connections req.conn).db) :
    (stepWith handle s req).2.databases db = s.databases db :=
  Proofs.Servers.Redis.Session.step_other_database handle s req h

/-- A step leaves the connection state of each other client intact. -/
theorem step_other_connection (s : ServerState Data) (req : Request DataCommand) {conn : Nat}
    (h : conn ≠ req.conn) : (stepWith handle s req).2.connections conn = s.connections conn :=
  Proofs.Servers.Redis.Session.step_other_connection handle s req h

/-- SELECT, including a rejected selection, leaves the entire map of databases intact. -/
theorem step_select_preserves_databases (s : ServerState Data) (conn : Nat) (index : Int32) :
    (stepWith handle s ⟨conn, .select index⟩).2.databases = s.databases :=
  Proofs.Servers.Redis.Session.step_select_preserves_databases handle s conn index

/-- Data replies depend only on the selected database and its contents. -/
theorem step_data_reply_local (s t : ServerState Data) (conn : Nat) (command : DataCommand)
    (hdb : (s.connections conn).db = (t.connections conn).db)
    (hdata : s.databases (s.connections conn).db = t.databases (t.connections conn).db) :
    (stepWith handle s ⟨conn, .data command⟩).1 =
      (stepWith handle t ⟨conn, .data command⟩).1 :=
  Proofs.Servers.Redis.Session.step_data_reply_local handle s t conn command hdb hdata

/-- With only database 0 configured, a core-only schedule on one connection preserves
core replies and occurrence IDs, and the final database 0 contains the core's final store. -/
theorem run_single_database (store : Store) (conn : Nat) (schedule : List (Nat × Redis.Command)) :
    run (ServerState.init 1 store) (schedule.map fun (id, command) => (id, ⟨conn, .data command⟩)) =
      let (log, final) := Redis.run store schedule
      (log.map (fun op => ⟨op.id, ⟨conn, .data op.req⟩, .data op.resp⟩), ServerState.init 1 final) :=
  Proofs.Servers.Redis.Session.run_single_database store conn schedule

end Silmaril.Servers.Redis.Session
