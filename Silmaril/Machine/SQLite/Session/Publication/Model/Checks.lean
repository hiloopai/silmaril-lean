module

import Silmaril.Machine.SQLite.Session.Publication.Model.Thms

namespace Silmaril.Machine.SQLite.Session.Publication.Model.Checks

private def old : ByteArray := ⟨#[1, 2, 3]⟩
private def new : ByteArray := ⟨#[7]⟩
private def s : World := World.connected "./db" (some ⟨old, 4⟩)
private def err : NotPublished := ⟨"injected refusal"⟩

-- The continuation after each callback can already see its acknowledgment.
private def twice : StateM World (List Observation × List Observation) := do
  let .error _ ← publisher.persistWith id new | return ([], [])
  let beforeRetry ← get
  let .ok () ← publisher.persistWith id new | return ([], [])
  let afterRetry ← get
  return (beforeRetry.log, afterRetry.log)

private def attempt : Observation := .attempt ⟨"./db", some old, new⟩

example : (twice.run { s with faults := [some err] }).1 =
  ([attempt, .ack (.refused err)], [attempt, .ack (.refused err), attempt, .ack .installed]) := by
  decide +kernel

-- Shrinking, followed by a same-value publication. The second attempt
-- names the newly acknowledged image. No suffix survives the first install.
private def shrunk := ((publisher.publish new).run s).2

example : shrunk.target = some ⟨new, 5⟩ := by decide +kernel
example : ((publisher.publish new).run shrunk).2.log =
  [attempt, .ack .installed, .attempt ⟨"./db", some new, new⟩, .ack .installed] := by
  decide +kernel
example : ((publisher.publish new).run shrunk).2.target = some ⟨new, 6⟩ := by decide +kernel

-- Probe the projected VFS between publications using its existing handler.
example : (((Spec.Vfs.readOp () "./db" 0 2).fold Spec.Vfs.storeHandler).run
  (shrunk.project () Spec.Vfs.Store.empty)).1 = .shortRead [7, 0] := by decide +kernel

-- External change of bytes alone or stamp alone. Refusal does not put
-- the connection baseline back over the target.
private def staleCheck (target : Option Image) : Bool :=
  let (reply, after) := (publisher.publish new).run { s with target }
  decide (reply = .refused ⟨"database changed since last snapshot"⟩ ∧
    after.target = target ∧ after.baseline = s.baseline)

example : staleCheck (some ⟨new, 4⟩) := by decide +kernel
example : staleCheck (some ⟨old, 5⟩) := by decide +kernel
example : staleCheck none := by decide +kernel
example : ((publisher.publish new).run { s with writable := false }).1 =
  .refused ⟨"read-only target"⟩ := by decide +kernel

private def missing := World.connected "fresh" none

example : ((publisher.publish new).run { missing with faults := [some err] }).2.target = none := by
  decide +kernel
example : ((publisher.publish new).run { missing with target := some ⟨.empty, 0⟩ }).1 =
  .refused ⟨"database changed since last snapshot"⟩ := by decide +kernel
example : ((publisher.publish .empty).run missing).2.target = some ⟨.empty, 1⟩ := by
  decide +kernel

end Silmaril.Machine.SQLite.Session.Publication.Model.Checks
