module

import Silmaril.Servers.Redis.SessionTransaction.TimedWatch.Thms

namespace Silmaril.Servers.Redis.SessionTransaction.TimedWatch

private def bytes (s : String) : Bytes := s.toUTF8.data.toList
private def key : Key := bytes "key"
private def marker : Key := bytes "marker"
private def start : Server := .ofTimedSession (.ofSession ⟨100, by decide⟩ (.init 2 Store.empty))
private def at110 : Lifetime.Millis := ⟨110, by decide⟩
private def at111 : Lifetime.Millis := ⟨111, by decide⟩
private def data (client id : Nat) (cmd : Lifetime.Expiry.Command) : Event :=
  .request client (.transaction (.command (id, .session (.data cmd))))
private def select (client id : Nat) (db : Int32) : Event :=
  .request client (.transaction (.command (id, .session (.select db))))
private def put (client id : Nat) (key : Key) : Event :=
  data client id (.core (.set key (bytes "value")))
private def expire (client id : Nat) (ttl : String) (guard : List Bytes := []) : Event :=
  data client id (.setExpiry .pexpire key (bytes ttl) guard)
private def exec : Event := .request 1 (.transaction .exec)
private def watch : Event := .request 1 (.watch key [])
private def multi : Event := .request 1 (.transaction .multi)
private def seed : Server := (run start [(0, put 2 0 key), (1, expire 2 1 "10")]).2
private def armed : Server := (run seed [(2, watch), (3, multi), (4, put 1 4 marker)]).2

private def entry (s : Server) (db : Nat) (key : Key) : Option Lifetime.Entry :=
  (s.timed.database db).bind fun data => data.entries key

-- EXEC detects elapsed time without deleting the retained entry or running the queue.
example :
    let elapsed := (step armed (.advance at111)).2
    let (obs, next) := step elapsed exec
    obs = (some .nullExec, []) ∧ (entry next 0 key).isSome ∧ entry next 0 marker = none ∧
      next.queues 1 = .idle ∧ next.watches 1 = {} := by cbv

-- Equality keeps a key visible for lookup and EXEC, while active cleanup can remove it.
example :
    let boundary := (step armed (.advance at110)).2
    let (lookup, _) := step boundary (data 2 5 (.query .pttl key))
    let (sweep, swept) := step boundary (.sweep 0 key)
    lookup = (some (.transaction (.immediate (.session (.data (.ok (.integer 0)))))), []) ∧
    (step boundary exec).1.1 =
      some (.transaction (.exec [.session (.data (.ok .ok))])) ∧
    sweep = (none, [⟨⟨0, key⟩, .activeExpiry⟩]) ∧ entry swept 0 key = none ∧
    (step swept exec).1 = (some .nullExec, []) := by
  cbv
  exact ⟨rfl, trivial⟩

-- Duplicate WATCH preserves the first registration, including its original expiry baseline.
example :
    let server := (run seed [(2, watch), (3, .advance at111), (4, watch), (5, multi)]).2
    (step server exec).1 = (some .nullExec, []) := by cbv

-- Lookup expiry clears just the stale flag. A recreation then dirties the same registration.
example :
    let stale := (run seed [(2, .advance at111), (3, watch)]).2
    let (obs, cleared) := step stale (data 2 4 (.persist key))
    let recreated := (step cleared (put 2 5 key)).2
    obs = (some (.transaction (.immediate (.session (.data (.ok (.integer 0)))))),
      [⟨⟨0, key⟩, .passiveExpiry⟩]) ∧
    cleared.watches 1 = ⟨.listening [⟨0, key⟩], []⟩ ∧
    (step (step cleared multi).2 exec).1 = (some (.transaction (.exec [])), []) ∧
    (step (step recreated multi).2 exec).1 = (some .nullExec, []) := by cbv

-- An admitted malformed setter stays an entry error, while a rejected command dirties the queue.
example :
    let server := (run armed [(5, expire 1 5 "bad"),
      (6, .request 1 (.wrongArity .unwatch)), (7, .advance at111)]).2
    (step server exec).1 = (some (.transaction (.error (.execAbort .previousErrors))), []) := by cbv

-- Validation precedes lookup. Future assignment, equal reassignment, PERSIST
-- and immediate deletion have distinct effects even though each replies 1.
example :
    let keyInDB : Watch.WatchedKey := ⟨0, key⟩
    let elapsed := (step seed (.advance at111)).2
    let steps := [(2, expire 2 2 "bad"), (3, expire 2 3 "20" [bytes "NX"]),
      (4, expire 2 4 "10"), (5, data 2 5 (.persist key)), (6, expire 2 6 "0")]
    ((run seed steps).1.map fun op => op.resp.2) =
      [[], [], [⟨keyInDB, .deadlineSet⟩], [⟨keyInDB, .persist⟩], [⟨keyInDB, .deadlineDelete⟩]] ∧
    (step elapsed (expire 2 2 "bad")).1.2 = [] ∧
    (entry (step elapsed (expire 2 2 "bad")).2 0 key).isSome ∧
    (step elapsed (expire 2 2 "10")).1.2 = [⟨keyInDB, .passiveExpiry⟩] := by
  cbv
  decide

-- DEL counts live removals once. An expired key gives a cleanup signal but adds
-- nothing to the DEL count, even if either key occurs more than once.
example :
    let server := (run seed [(2, watch), (3, put 2 3 marker), (4, .advance at111)]).2
    let (obs, _) := step server (data 2 5 (.core (.del marker [key, marker, key])))
    obs = (some (.transaction (.immediate (.session (.data (.ok (.integer 1)))))),
      [⟨⟨0, key⟩, .passiveExpiry⟩, ⟨⟨0, marker⟩, .coreWrite⟩]) := by cbv

-- FIFO SELECT changes where later entries run. Expiry uses the EXEC snapshot,
-- and a peer watching the selected DB sees the mutation.
example :
    let setup := (run seed [(2, watch), (3, select 2 3 1), (4, put 2 4 key),
      (5, .request 2 (.watch key [])), (6, multi), (7, select 1 7 1),
      (8, expire 1 8 "50"), (9, data 1 9 (.query .pttl key)), (10, .advance at110)]).2
    let (obs, next) := step setup exec
    obs = (some (.transaction (.exec [.session .ok, .session (.data (.ok (.integer 1))),
      .session (.data (.ok (.integer 50)))])), [⟨⟨1, key⟩, .deadlineSet⟩]) ∧
    (entry next 0 key).isSome ∧
    (entry next 1 key).bind (fun e => e.deadline.map Subtype.val) = some 160 ∧
    (next.watches 2).registration = .dirty := by
  cbv
  exact ⟨rfl, trivial⟩

end Silmaril.Servers.Redis.SessionTransaction.TimedWatch
