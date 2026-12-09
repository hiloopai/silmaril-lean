module

public import Silmaril.Machine.SQLite.Session.Publication.Model.Defs
public import Silmaril.Machine.SQLite.Session.Publication.Thms
public import Silmaril.Machine.SQLite.Spec.Vfs.Thms

@[expose] public section

namespace Silmaril.Machine.SQLite.Session.Publication.Model

variable (s : World) (bytes : ByteArray)

/-- Pointwise semantics including both observations, even on refusal. -/
theorem run_publish :
    (publisher.publish bytes).run s =
      (s.reply, { s.finish bytes s.reply with
        revLog := .ack s.reply :: .attempt (s.attempt bytes) :: s.revLog }) := rfl

theorem run_persistWith {σ : Type} (bytesOf : σ → ByteArray) (snapshot : σ) :
    (publisher.persistWith bytesOf snapshot).run s =
      (s.reply.result, ((publisher.publish (bytesOf snapshot)).run s).2) := rfl

theorem log_publish :
    ((publisher.publish bytes).run s).2.log =
      s.log ++ [.attempt (s.attempt bytes), .ack s.reply] := by
  simp [run_publish, World.log, List.reverse_cons]

theorem installed (h : s.reply = .installed) :
    let after := ((publisher.publish bytes).run s).2
    after.target = some (s.fresh bytes) ∧ after.baseline = after.target := by
  simp [run_publish, h, World.finish]

theorem refused (e : NotPublished) (h : s.reply = .refused e) :
    let after := ((publisher.publish bytes).run s).2
    after.target = s.target ∧ after.baseline = s.baseline := by
  simp [run_publish, h, World.finish]

theorem stale (h : s.target ≠ s.baseline) :
    s.reply = .refused ⟨"database changed since last snapshot"⟩ := by
  simp [World.reply, h]

theorem installed_iff :
    s.reply = .installed ↔ s.target = s.baseline ∧ s.writable ∧ s.faults.headD none = none := by
  unfold World.reply
  cases s.faults.headD none <;> cases s.writable <;> by_cases h : s.target = s.baseline <;>
    simp [h]

theorem valid :
    let (reply, after) := (publisher.publish bytes).run s
    reply.Valid (s.attempt bytes) (s.target.map Image.bytes)
      (after.target.map Image.bytes) (after.baseline.map Image.bytes) := by
  rw [run_publish]
  cases h : s.reply <;> simp [Ack.Valid, World.attempt, World.finish, World.fresh]
  exact congrArg (Option.map Image.bytes) ((installed_iff s).mp h).1

/-- With one injected refusal and no interference, retry sees the same
baseline, then installs. This is a property of the specified fault script. -/
theorem retry (e : NotPublished) (current : s.target = s.baseline)
    (allowed : s.writable = true) (script : s.faults = [some e]) :
    let first := (publisher.publish bytes).run s
    let second := (publisher.publish bytes).run first.2
    first.1 = .refused e ∧ second.1 = .installed ∧
      second.2.log = s.log ++ [.attempt (s.attempt bytes), .ack (.refused e),
                                .attempt (s.attempt bytes), .ack .installed] := by
  simp [run_publish, World.reply, World.finish, World.log, World.attempt,
    current, allowed, script, List.reverse_cons]

variable {N : Type} [DecidableEq N] (name : N) (background : Spec.Vfs.Store N)

/-- Whole-image replacement, including creation and removal of an old suffix. -/
theorem project_installed (h : s.reply = .installed) :
    ((publisher.publish bytes).run s).2.project name background =
      (s.project name background).set name s.path (some bytes.data.toList) := by
  funext n path
  by_cases key : n = name ∧ path = s.path <;>
    simp [run_publish, World.project, World.finish, World.fresh, h, Spec.Vfs.Store.set, key]

theorem project_refused (e : NotPublished) (h : s.reply = .refused e) :
    ((publisher.publish bytes).run s).2.project name background =
      s.project name background := by
  simp [run_publish, World.project, World.finish, h]

theorem project_other (n : N) (path : String) (other : ¬ (n = name ∧ path = s.path)) :
    ((publisher.publish bytes).run s).2.project name background n path =
      background n path := by
  rw [run_publish]
  exact Spec.Vfs.Store.set_other _ _ _ _ _ _ other

end Silmaril.Machine.SQLite.Session.Publication.Model
