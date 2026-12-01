module

import Silmaril.Servers.Redis.ClockedTransaction.Watch.Thms
import Silmaril.Servers.Redis.ClockedTransaction.Watch.Overlap.Thms
import Silmaril.Servers.Redis.SessionTransaction.TimedWatch.Thms

namespace Silmaril.Servers.Redis.ClockedTransaction.Watch

open Data (Limits)
open Lifetime (Millis)
open Effects (Effect)
open SessionTransaction.Watch (WatchedKey)

private def k : Key := [0, 255]
private def j : Key := [255, 0]
private def t10 : Millis := ⟨10, by decide⟩
private def t11 : Millis := ⟨11, by decide⟩
private def persistent : Data.ClockedStore.Entry := ⟨.string [9], none⟩
private def ticking : Data.ClockedStore.Entry := { persistent with deadline := some t10 }

private def start (now : Millis) (entry : Data.ClockedStore.Entry) : State :=
  .start (.init now 2 (fun key => if key = k then some entry else none))

private def call (id client : Nat) (action : Action) : Invocation Action :=
  ⟨id, client, action, id * 2, id * 2 + 1⟩

private def issue (s : State) (id client : Nat) (action : Action) :=
  dispatch Limits.default s (call id client action)

private def tx (action : ClockedTransaction.Action) : Action := .transaction action
private def cmd (request : ClockedSession.Wire.Request) : Action :=
  tx (.command (.session request))
private def data (command : Data.ClockedStore.Command) : Action := cmd (.session (.data command))
private def get : Action := data (.at k (.value .get))
private def set : Action := data (.at k (.value (.set [9])))
private def select1 : Action := cmd (.session (.select 1))
private def badExec : Action := tx (.rejected (.session (.transaction (.wrongArity .exec))))

private def effect (db : Nat) (key : Key) (kind : Effects.Kind) : Effect := ⟨⟨db, key⟩, kind⟩

private def retained (s : State) (db : Nat) : Option Data.ClockedStore.Entry :=
  (s.server.database db).bind (·.entries k)

private def did (s : State) (id client : Nat) (action : Action) : Except Exclusion State :=
  (issue s id client action).map Result.after

-- Duplicate WATCH at a later clock preserves the original non-stale snapshot.
-- The issuer's failed EXEC leaves the retained overdue entry for a real lookup.
example :
    (do
      let original ← did (start t10 ticking) 1 0 (.watch k [])
      let advanced ← runStep Limits.default original (.advance t11)
      let duplicate ← did advanced.after 2 0 (.watch k [])
      let opened ← did duplicate 3 0 (tx .multi)
      let queued ← did opened 4 0 get
      let exec ← issue queued 5 0 (tx .exec)
      pure (duplicate.listeners.forClient 0, exec.reply, exec.effects, exec.slots.length,
        exec.after.listeners.forClient 0, retained exec.after 0)) =
    .ok ([⟨0, ⟨0, k⟩, false⟩], some .nullExec, [], 0, [], some ticking) := rfl

-- A stale-at-WATCH registration is cleared by a passive delete. The next
-- recreation signals a retained value and the same client is now invalidated.
example :
    (do
      let watched ← did (start t11 ticking) 1 0 (.watch k [])
      let lookup ← issue watched 2 1 get
      let written ← issue lookup.after 3 1 set
      pure (lookup.effects, lookup.after.listeners.forClient 0, lookup.after.listeners.dirty 0,
        retained lookup.after 0, written.effects, written.after.listeners.dirty 0,
        written.after.listeners.forClient 0)) =
    .ok ([effect 0 k .passiveExpiry], [⟨0, ⟨0, k⟩, false⟩], false, none,
      [effect 0 k .write], true, []) := rfl

-- Active sampling at equality deletes a key that WATCH saw as live. Same-value
-- SET on a stale key emits absence before retention within a single handler.
example :
    (do
      let active ← did (start t10 ticking) 1 0 (.watch k [])
      let sampled ← runStep Limits.default active (.sample 0 k)
      let stale ← did (start t11 ticking) 2 0 (.watch k [])
      let written ← issue stale 3 1 set
      pure (sampled.effects, sampled.after.listeners.dirty 0, retained sampled.after 0,
        written.effects, written.after.listeners.dirty 0)) =
    .ok ([effect 0 k .activeExpiry], true, none,
      [effect 0 k .passiveExpiry, effect 0 k .write], true) := rfl

-- A retained signal stops at the first stale watcher in the sourced listener
-- loop. This tests the delivery interface directly on a seeded listener list.
-- Its leading live client is also unregistered from another DB/key.
example :
    let target : WatchedKey := ⟨0, k⟩
    let peer : WatchedKey := ⟨1, j⟩
    let w := ((Listeners.empty.add ⟨0, target, false⟩).add ⟨0, peer, false⟩
      |>.add ⟨1, target, true⟩).add ⟨2, target, false⟩
    let retainedTouch := effect 0 k .write
    let absentTouch := effect 0 k .passiveExpiry
    let after := w.deliver retainedTouch
    let removed := after.deliver absentTouch
    let again := (removed.clear 1).add ⟨3, target, false⟩ |>.add ⟨1, target, false⟩
    (w.invalidated retainedTouch, after.forKey target, after.forKey peer, after.dirty 2,
      after.invalidated absentTouch, removed.forKey target, removed.dirty 1, again.forKey target) =
      ([0], [⟨1, target, true⟩, ⟨2, target, false⟩], [], false,
        [2], [⟨1, target, false⟩], false, [⟨3, target, false⟩, ⟨1, target, false⟩]) := rfl

-- SELECT changes only the issuer's route. Successful EXEC runs queued UNWATCH
-- with its original occurrence, while peer watchers see only the DB1 signal.
example :
    (do
      let a ← did (start t10 persistent) 1 0 (.watch k [])
      let b ← did a 2 1 select1
      let c ← did b 3 1 (.watch k [])
      let d ← did c 4 2 (.watch k [])
      let e ← did d 5 0 (tx .multi)
      let f ← did e 6 0 select1
      let g ← did f 7 0 .unwatch
      let h ← did g 8 0 set
      let result ← issue h 9 0 (tx .exec)
      pure (g.listeners.forClient 0, result.slots.map (fun (slot : ExecutedSlot) => (slot.origin.id, slot.origin.client,
          slot.origin.invoked, slot.origin.returned, slot.after.now.val)),
        result.effects, result.after.listeners.forClient 0, result.after.listeners.dirty 1,
        result.after.listeners.dirty 2, (result.after.server.session.connections 0).db)) =
    .ok ([⟨0, ⟨0, k⟩, false⟩], [(6, 0, 12, 13, 10), (7, 0, 14, 15, 10), (8, 0, 16, 17, 10)],
      [effect 1 k .write], [], true, false, 1) := rfl

-- A rejected command dirties the queue independently of the watch flag.
-- Neither queued UNWATCH nor SELECT executes on the dirty EXEC path.
example :
    (do
      let a ← did (start t10 persistent) 1 0 (.watch k [])
      let b ← did a 2 0 (tx .multi)
      let w ← issue b 3 0 (.watch j [])
      let c ← did w.after 4 0 .unwatch
      let d ← did c 5 0 select1
      let e ← did d 6 1 set
      let rejected ← did e 7 0 (.wrongArity .watch)
      let result ← issue rejected 8 0 (tx .exec)
      pure (w.reply, e.listeners.dirty 0, result.reply, result.effects, result.slots.length,
        result.after.listeners.dirty 0, (result.after.server.session.connections 0).db)) =
    .ok (some .watchInsideMulti, true, some (.dispatch (.error (.execAbort .previousErrors))),
      [], 0, false, 0) := rfl

example :
    (do
      let watched ← did (start t10 persistent) 1 0 (.watch k [])
      let a ← issue watched 2 0 (tx .exec)
      let b ← issue a.after 3 0 (tx .discard)
      let c ← issue b.after 4 0 badExec
      pure (a.after.listeners.forClient 0, b.after.listeners.forClient 0, c.reply,
        c.after.listeners.forClient 0)) =
    .ok ([⟨0, ⟨0, k⟩, false⟩], [⟨0, ⟨0, k⟩, false⟩],
      some (.dispatch (.error (.execAbort .wrongArity))), []) := rfl

-- Deferred handlers are explicit even inside MULTI. A late exclusion from a
-- seeded FIFO returns an error with no partial state or earlier slot result.
example :
    (do
      let opened ← did (start t10 persistent) 1 0 (tx .multi)
      issue opened 2 0 (data (.at k (.value .lpop)))) =
    .error (.effect .outsideProfile) := rfl

example :
    let initial := start t10 persistent
    let good : Invocation Queued := ⟨1, 0, .handler (.session (.session (.select 1))), 2, 3⟩
    let outside : Invocation Queued := ⟨2, 0, .handler .invalidScoreBound, 4, 5⟩
    issue (initial.setQueue 0 (.multi [outside, good] false)) 3 0 (tx .exec) =
      .error (.effect .outsideProfile) := rfl

-- TimedWatch's grouped DEL puts the stale key first even when it was second
-- in argv. Ordered touch replay cannot use that projection with expiry.
example :
    let old : Lifetime.Database := ⟨t11, fun key =>
      if key = j then some ⟨.string [9], some t10⟩
      else if key = k then some ⟨.string [9], none⟩ else none⟩
    let before := Data.ClockedStore.embedLifetime old
    let ordered := Effects.deleteEffects 0 before [k, j]
    let grouped := SessionTransaction.TimedWatch.coreEffects 0 old (.del k [j]) (.integer 1)
    (ordered.map (·.target.key), grouped.map (·.key.key)) = ([k, j], [j, k]) := rfl

end Silmaril.Servers.Redis.ClockedTransaction.Watch
