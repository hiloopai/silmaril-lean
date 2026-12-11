module

public import Silmaril.Machine.SQLite.Session.VacuumInto.Model.Defs
public import Silmaril.Machine.SQLite.Session.VacuumInto.Thms
public import Silmaril.Machine.SQLite.Session.Publication.Model.Thms
import Silmaril.Proofs.Machine.SQLite.Session.VacuumInto.Model

public section
namespace Silmaril.Machine.SQLite.Session.VacuumInto.Model

open Silmaril.Formats Silmaril.Formats.Sqlite
open Publication.Model (World Image)
open BTree.Wire.Tree (Limits)

theorem source_read (i : Input) (target : Option Image) (offset count : Nat) :
    ((Spec.Vfs.readOp () "src" offset count).fold Spec.Vfs.storeHandler).run (i.store target) =
      (Spec.Vfs.readFile i.source.data.data.toList offset count, i.store target) := rfl

theorem bindings (target : Option Image) (path : String) :
    (resolve target path = some .main ↔ path = "src") ∧
    (resolve target path = some .target ↔ path = "out" ∧ target.isSome) :=
  Proofs.Machine.SQLite.Session.VacuumInto.Model.bindings target path

theorem opened (i : Input) : i.openTarget = World.connected "out" (some blank) :=
  Proofs.Machine.SQLite.Session.VacuumInto.Model.opened i

theorem probe (i : Input) : i.probe = (.ok 0, i.store i.openTarget.target) :=
  Proofs.Machine.SQLite.Session.VacuumInto.Model.probe i

theorem acquire {ours peer next : Locking.Hold} {req : Locking.Request}
    (h : acquire? ours peer req = some next) :
    Locking.Step (holders ours peer) (holders next peer) :=
  Proofs.Machine.SQLite.Session.VacuumInto.Model.acquire h

theorem writer :
    writer? = some (.exclusive true) ∧
    Locking.Step (holders .none .none) (holders .shared .none) ∧
    Locking.Step (holders .shared .none) (holders .reserved .none) ∧
    Locking.Step (holders .reserved .none) (holders .pending .none) ∧
    Locking.Step (holders .pending .none) (holders (.exclusive true) .none) :=
  Proofs.Machine.SQLite.Session.VacuumInto.Model.writer

theorem reader_class (i : Input) :
    i.reader? = if i.peer.level.rank < Locking.Level.pending.rank then some .shared else none :=
  Proofs.Machine.SQLite.Session.VacuumInto.Model.reader_class i

theorem transaction (i : Input) (l : Limits) (h : i.autocommit = false) :
    run i l = .error (.statement, none) := by
  rw [run, VacuumInto.transaction (q := i.call) h]

theorem busy (i : Input) (l : Limits) (h : i.autocommit = true) (blocked : i.reader? = none) :
    run i l = .error (.sourceBusy i.opened (.present .target 0), some i.openTarget) :=
  Proofs.Machine.SQLite.Session.VacuumInto.Model.busy i l h blocked

/-- A competing EXCLUSIVE lock on main leaves a newly created empty object with no log. -/
theorem created_busy (i : Input) (l : Limits) (h : i.autocommit = true)
    (absent : i.existing = false) (peer : i.peer = .exclusive true) :
    run i l = .error (.sourceBusy ⟨"out", .target, none, 0, 1⟩ (.present .target 0),
      some (World.connected "out" (some blank))) := by
  have blocked : i.reader? = none := by rw [reader_class, peer]; decide
  rw [busy i l h blocked, opened]
  simp [Input.opened, Input.initial, absent]

theorem publication (i : Input) (bytes : ByteArray) :
    let r := i.receipt bytes
    (i.publish bytes).2.log = [.attempt r.sent, .ack r.reply] ∧
    r.reply.Valid r.sent r.entry r.after r.nextBaseline :=
  Proofs.Machine.SQLite.Session.VacuumInto.Model.publication i bytes

theorem succeeds (i : Input) (l : Limits) (h : i.autocommit = true) (free : i.reader? = some .shared)
    (prepared : ∃ c, Vacuum.Detached.prepare i.source l i.call.request = .ok c) :
    ∃ s, run i l = .ok s :=
  Proofs.Machine.SQLite.Session.VacuumInto.Model.succeeds i l h free prepared

variable {i : Input} {l : Limits}

theorem Success.checks (s : Success i l) :
    preflight i.call = .ok ⟨s.a.eligible⟩ ∧
    checkOpen s.a.eligible i.opened = .ok ⟨s.a.eligible, s.a.empty⟩ :=
  Proofs.Machine.SQLite.Session.VacuumInto.Model.checks s

theorem Success.rely (s : Success i l) : Rely s.a s.ok.receipt s.host 1 2 3 :=
  Proofs.Machine.SQLite.Session.VacuumInto.Model.rely s

theorem Success.delivered (s : Success i l) :
    let w := (i.publish s.c.bytes.data).2
    s.a.snapshot = i.source ∧
    w.log = [.attempt (attempt s.a s.c), .ack .installed] ∧
    i.store w.target () "out" = some s.c.bytes.data.data.toList ∧
    ∃ r : Vacuum.Detached.Replay s.c.before s.c.bytes i.call.request,
      Vacuum.Detached.replay s.c.before s.c.bytes i.call.request = .ok r :=
  Proofs.Machine.SQLite.Session.VacuumInto.Model.delivered s

end Silmaril.Machine.SQLite.Session.VacuumInto.Model
