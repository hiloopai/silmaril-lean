module

public import Silmaril.Machine.SQLite.Session.VacuumInto.Model.Defs
public import Silmaril.Machine.SQLite.Session.VacuumInto.Thms
public import Silmaril.Machine.SQLite.Session.Publication.Model.Thms

public section
namespace Silmaril.Proofs.Machine.SQLite.Session.VacuumInto.Model

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Machine.SQLite Silmaril.Machine.SQLite.Session
open Silmaril.Machine.SQLite.Session.VacuumInto Silmaril.Machine.SQLite.Session.VacuumInto.Model
open Publication.Model (World Image)
open BTree.Wire.Tree (Limits)

theorem acquire {ours peer next : Locking.Hold} {req : Locking.Request}
    (h : acquire? ours peer req = some next) :
    Locking.Step (holders ours peer) (holders next peer) := by
  cases hs : Locking.step ours req with
  | none => simp [acquire?, hs] at h
  | some p =>
    obtain ⟨ls, level⟩ := p
    simp [acquire?, hs] at h
    obtain ⟨free, rfl⟩ := h
    have eq : holders level peer = (holders ours peer).set false level := by
      funext j
      cases j <;> rfl
    rw [eq]
    apply Locking.Step.acquire _ false req ls level hs
    intro j hj
    cases j
    · exact (hj rfl).elim
    · exact free

theorem writer :
    writer? = some (.exclusive true) ∧
    Locking.Step (holders .none .none) (holders .shared .none) ∧
    Locking.Step (holders .shared .none) (holders .reserved .none) ∧
    Locking.Step (holders .reserved .none) (holders .pending .none) ∧
    Locking.Step (holders .pending .none) (holders (.exclusive true) .none) := by
  exact ⟨by decide, acquire (req := .shared) (by decide), acquire (req := .reserved) (by decide),
    acquire (req := .exclusive) (by decide), acquire (req := .exclusive) (by decide)⟩

theorem bindings (target : Option Image) (path : String) :
    (resolve target path = some .main ↔ path = "src") ∧
    (resolve target path = some .target ↔ path = "out" ∧ target.isSome) := by
  by_cases src : path = "src"
  · simp [resolve, src]
  by_cases dst : path = "out" <;> cases target <;> simp [resolve, src, dst]

theorem opened (i : Input) : i.openTarget = World.connected "out" (some blank) := by
  cases h : i.existing <;> simp [Input.openTarget, Input.initial, h]

theorem probe (i : Input) : i.probe = (.ok 0, i.store i.openTarget.target) := by
  unfold Input.probe
  rw [opened]
  rfl

theorem publication (i : Input) (bytes : ByteArray) :
    let r := i.receipt bytes
    (i.publish bytes).2.log = [.attempt r.sent, .ack r.reply] ∧
    r.reply.Valid r.sent r.entry r.after r.nextBaseline := by
  refine ⟨?_, Publication.Model.valid i.openTarget bytes⟩
  exact Publication.Model.log_publish i.openTarget bytes

theorem destination (i : Input) : EmptyDestination i.call i.opened := by
  cases h : i.existing <;> simp [EmptyDestination, Input.call, Input.opened, Input.initial, h, blank]

theorem busy (i : Input) (l : Limits) (h : i.autocommit = true) (blocked : i.reader? = none) :
    run i l = .error (.sourceBusy i.opened (.present .target 0), some i.openTarget) := by
  have e : Eligible i.call := ⟨h, rfl⟩
  unfold Eligible at e
  simp [run, probe, preflight, e, checkOpen, destination, readSource, blocked, VacuumInto.busy]

variable {i : Input} {l : Limits}

theorem snapshot (s : Success i l) : s.a.snapshot = i.source := by
  have h := s.granted
  simp [admit, Input.call] at h
  exact congrArg Admitted.snapshot (Except.ok.inj h.symm)

theorem rely (s : Success i l) : Rely s.a s.ok.receipt s.host 1 2 3 := by
  have hr := Option.some.inj s.ok.reported
  rw [← hr]
  refine ⟨by decide, rfl, ⟨rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Success.host, Input.image, Input.opened, opened, World.connected, blank]
  · intro t _
    have installed : i.openTarget.reply = .installed := by
      simp [opened, World.connected, World.reply]
    have target := (Publication.Model.installed i.openTarget s.c.bytes.data installed).1
    change (i.publish _).2.target = _ at target
    by_cases h : t < 3 <;> simp [Success.host, resolve, Input.opened, target, opened, World.connected, h]
  · intro t ht _
    rw [s.a.selected]
    exact ⟨rfl, ⟨ht, rfl, s.reader⟩, congrArg (fun b : Bytes => some b.data) (snapshot s).symm⟩
  · intro t ht _
    exact ⟨ht, rfl, s.writer⟩
  · rfl
  · rfl

theorem reader_class (i : Input) :
    i.reader? = if i.peer.level.rank < Locking.Level.pending.rank then some .shared else none := by
  unfold Input.reader?
  cases i.peer with
  | exclusive via => cases via <;> decide
  | _ => decide

theorem checks (s : Success i l) :
    preflight i.call = .ok ⟨s.a.eligible⟩ ∧
    checkOpen s.a.eligible i.opened = .ok ⟨s.a.eligible, s.a.empty⟩ := by
  have e := s.a.eligible
  unfold Eligible at e
  simp [preflight, checkOpen, e, s.a.empty]

theorem delivered (s : Success i l) :
    let w := (i.publish s.c.bytes.data).2
    s.a.snapshot = i.source ∧
    w.log = [.attempt (attempt s.a s.c), .ack .installed] ∧
    i.store w.target () "out" = some s.c.bytes.data.data.toList ∧
    ∃ r : Vacuum.Detached.Replay s.c.before s.c.bytes i.call.request,
      Vacuum.Detached.replay s.c.before s.c.bytes i.call.request = .ok r := by
  have log := (publication i s.c.bytes.data).1
  rw [Option.some.inj s.ok.reported, s.ok.aligned.2.1, s.ok.installed] at log
  obtain ⟨dst, _, _, _, actual, image, rfl, replay⟩ := s.ok.replay (rely s)
  refine ⟨snapshot s, log, ?_, replay⟩
  change resolve (i.publish _).2.target "out" = some .target at dst
  change i.image (i.publish _).2.target .target = some _ at image
  simp [Input.store, dst, image]

private theorem acknowledged (a : Admitted i.call i.opened) (c : Candidate a l) :
    ∃ ok, finish a c (some (i.receipt c.bytes.data)) = .ok ok := by
  have aligned : Matches a c (i.receipt c.bytes.data) := by
    refine ⟨rfl, ?_, (publication i c.bytes.data).2⟩
    change i.openTarget.attempt _ = _
    rw [opened]
    rfl
  have reply : (i.receipt c.bytes.data).reply = .installed := by
    change i.openTarget.reply = _
    simp [opened, World.connected, World.reply]
  unfold finish
  simp [aligned]
  split
  · exact ⟨_, rfl⟩
  · rename_i why no
    rw [reply] at no
    cases no

theorem succeeds (i : Input) (l : Limits) (h : i.autocommit = true) (free : i.reader? = some .shared)
    (prepared : ∃ c, Vacuum.Detached.prepare i.source l i.call.request = .ok c) :
    ∃ s, run i l = .ok s := by
  have e : Eligible i.call := ⟨h, rfl⟩
  unfold Eligible at e
  simp [run, probe, preflight, e, checkOpen, destination]
  unfold readSource
  simp only [free, dite_true, writer.1]
  split
  · rename_i err ha
    simp [admit, Input.call] at ha
  · rename_i a ha
    have hs : a.snapshot = i.source := by
      simp [admit, Input.call] at ha
      exact congrArg Admitted.snapshot (Except.ok.inj ha.symm)
    split
    · rename_i err hc
      unfold prepare at hc
      have ok : ∃ c, Vacuum.Detached.prepare a.snapshot l i.call.request = .ok c := by
        rw [hs]
        exact prepared
      obtain ⟨_, ok⟩ := ok
      rw [ok] at hc
      cases hc
    · rename_i c hc
      split
      · rename_i err hf
        obtain ⟨_, ok⟩ := acknowledged a c
        rw [ok] at hf
        cases hf
      · exact ⟨_, rfl⟩

end Silmaril.Proofs.Machine.SQLite.Session.VacuumInto.Model
