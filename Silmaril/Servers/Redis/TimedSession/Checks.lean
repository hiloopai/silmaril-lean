module

import Silmaril.Servers.Redis.TimedSession.Thms

namespace Silmaril.Servers.Redis.TimedSession

private def bytes (s : String) : Bytes := s.toUTF8.data.toList
private def key : Key := bytes "shared"
private def at100 : Lifetime.Millis := ⟨100, by decide⟩
private def at110 : Lifetime.Millis := ⟨110, by decide⟩
private def at111 : Lifetime.Millis := ⟨111, by decide⟩
private def start : Server := Server.ofSession at100 (.init 2 Store.empty)

private def data (client : Nat) (command : Lifetime.Expiry.Command) : Event :=
  .request ⟨client, .data command⟩

private def seeded : Server :=
  (run start [
    (1, data 1 (.core (.set key (bytes "zero")))),
    (2, data 1 (.setExpiry .pexpire key (bytes "10") [bytes "NX"])),
    (3, .request ⟨2, .select 1⟩),
    (4, data 2 (.core (.set key (bytes "one")))),
    (5, data 2 (.setExpiry .pexpireat key (bytes "110") []))]).2

/-- At equality, active cleanup removes only the sampled DB's entry. A lookup in
the other DB still sees its entry at equality, then removes it at the later snapshot. -/
example :
    let (log, final) := run seeded [
      (6, .advance at110),
      (7, data 1 (.query .pttl key)),
      (8, .sweep 1 key),
      (9, data 2 (.core (.get key))),
      (10, data 1 (.core (.get key))),
      (11, .request ⟨2, .select 2⟩),
      (12, .request ⟨2, .ping none⟩),
      (13, .advance at111),
      (14, data 1 (.query .pttl key))]
    (log.map (·.resp), final.now, (final.session.connections 2).db) =
      ([none, some (.data (.ok (.integer 0))), none, some (.data (.ok .null)),
        some (.data (.ok (.bulk (bytes "zero")))), some (.error .databaseOutOfRange),
        some .pong, none, some (.data (.ok (.integer (-2))))], at111, 1) := rfl

/-- The projected sequence follows SELECT and retains even a decreasing clock input.
Lifetime clamps that reading, so a later relative expiry still uses 110. -/
example :
    let schedule : List (Nat × Event) := [
      (20, .advance at110),
      (21, .request ⟨2, .select 1⟩),
      (22, .advance at100),
      (23, data 2 (.core (.set key []))),
      (24, data 2 (.setExpiry .pexpire key (bytes "10") [])),
      (25, data 1 (.query .pttl key)),
      (26, data 2 (.query .pexpiretime key)),
      (27, .sweep 0 key)]
    let (log, final) := run start schedule
    ((databaseLog 1 start log).map (fun op => (op.id, op.resp)),
      (final.database 1).map (·.now)) =
      ([(20, none), (22, none), (23, some (.ok .ok)),
        (24, some (.ok (.integer 1))), (26, some (.ok (.integer 120)))], some at110) := rfl

end Silmaril.Servers.Redis.TimedSession
