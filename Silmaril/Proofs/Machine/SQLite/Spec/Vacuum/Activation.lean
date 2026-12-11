module

public import Silmaril.Machine.SQLite.Spec.Vacuum.Activation.Defs
import Silmaril.Formats.Sqlite.Vacuum.Undo.Thms
import Silmaril.Formats.Sqlite.Vacuum.Rollback.Thms

public section
namespace Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Activation

open Silmaril.Formats Silmaril.Formats.Sqlite.Vacuum Silmaril.Formats.Sqlite.Vacuum.Rollback
open Silmaril.Machine Silmaril.Machine.SQLite.Spec.Vacuum.Activation

variable {σ : Type} {v : Observations σ} {perform : Op → StateM σ Bool}
  {source undo : Bytes} {start staged active : σ}

private theorem execute_cons (op : Op) (ops : List Op) (s : σ) :
    execute perform (op :: ops) s =
      if (perform op s).1 then execute perform ops (perform op s).2
      else (.error op, (perform op s).2) := by
  rcases p : perform op s with ⟨ack, u⟩
  cases ack <;> simp [execute, bind, StateT.bind, p, pure, StateT.pure]

private theorem ack_cons {op : Op} {ops : List Op} {s t : σ}
    (h : execute perform (op :: ops) s = (.ok (), t)) :
    ∃ u, perform op s = (true, u) ∧ execute perform ops u = (.ok (), t) := by
  rw [execute_cons] at h
  rcases p : perform op s with ⟨ack, u⟩
  cases ack <;> simp [p] at h
  · cases h
  · exact ⟨u, rfl, h⟩

theorem activation_cut (perform : Op → StateM σ Bool) (start : σ) :
    run perform start =
      match execute perform stage start with
      | (.error op, stopped) => (.error op, stopped)
      | (.ok (), ready) =>
        let reply := perform .activate ready
        if reply.1 then execute perform (arm.tail ++ replace ++ commit) reply.2
        else (.error .activate, reply.2) := by
  rw [run_split perform stage (.activate :: (arm.tail ++ replace ++ commit)) rfl]
  rcases p : execute perform stage start with ⟨r, t⟩
  cases r with
  | ok x => cases x; simp [bind, StateT.bind, p, execute_cons]
  | error op => simp [bind, StateT.bind, pure, StateT.pure, p]

private theorem reassemble (undo : Bytes) (h : 0 < undo.length) :
    activateByte undo (inactive undo) = undo := by
  apply Bytes.ext
  rw [Bytes.length_eq_toList_length] at h
  cases u : undo.toList with
  | nil => simp [u] at h
  | cons x xs => simp [activateByte, inactive, SqliteVfs.overwrite, u]

theorem staged_bytes (e : Effects v perform source undo)
    (h : execute perform stage start = (.ok (), staged)) :
    let locked := (perform .lock start).2
    v.held locked ∧ v.database locked = source ∧
    v.held staged ∧ v.database staged = source ∧ v.journal staged = some (inactive undo) := by
  unfold stage at h
  obtain ⟨a, lock, h⟩ := ack_cons h
  obtain ⟨b, check, h⟩ := ack_cons h
  obtain ⟨c, create, h⟩ := ack_cons h
  obtain ⟨d, write, h⟩ := ack_cons h
  obtain ⟨f, sync, h⟩ := ack_cons h
  obtain ⟨g, dir, h⟩ := ack_cons h
  have : g = staged := congrArg Prod.snd h
  subst g
  have ha := e.lock lock
  have db := e.compare ha check
  obtain ⟨hb, dbb⟩ := e.preserve (by decide) ha check
  obtain ⟨hc, dbc⟩ := e.preserve (by decide) hb create
  obtain ⟨hd, dbd⟩ := e.preserve (by decide) hc write
  obtain ⟨hf, dbf⟩ := e.preserve (by decide) hd sync
  obtain ⟨hg, dbg⟩ := e.preserve (by decide) hf dir
  rw [lock]
  exact ⟨ha, db, hg, by rw [dbg, dbf, dbd, dbc, dbb, db],
    by rw [e.sync (by decide) hf dir, e.sync (by decide) hd sync, e.body hc write]⟩

theorem activation_bytes (e : Effects v perform source undo) (nonempty : 0 < undo.length)
    (h : execute perform stage start = (.ok (), staged))
    (ack : perform .activate staged = (true, active)) :
    v.held active ∧ v.database active = source ∧ v.journal active = some undo := by
  obtain ⟨_, _, held, db, body⟩ := staged_bytes e h
  obtain ⟨lock, unchanged⟩ := e.preserve (by decide) held ack
  refine ⟨lock, unchanged.trans db, ?_⟩
  rw [e.activate held ack, body, Option.map_some, reassemble undo nonempty]

theorem stale_source (e : Effects v perform source undo) {locked : σ}
    (lock : perform .lock start = (true, locked)) (stale : v.database locked ≠ source) :
    run perform start = (.error .checkSource, (perform .checkSource locked).2) := by
  rcases reply : perform .checkSource locked with ⟨b, s⟩
  cases b
  · change execute perform (.lock :: .checkSource :: schedule.drop 2) start = _
    rw [execute_cons, lock]
    simp [execute_cons, reply]
  · exact (stale (e.compare (e.lock lock) reply)).elim

variable {sector : Nat} {nonce : UInt32}

theorem activated (e : Effects v perform source undo)
    (bound : Undo.encode? source sector nonce = some undo)
    (h : execute perform stage start = (.ok (), staged))
    (ack : perform .activate staged = (true, active)) :
    v.held active ∧ v.database active = source ∧ v.journal active = some undo ∧
      Undo.encode? (v.database (perform .lock start).2) sector nonce = v.journal active := by
  obtain ⟨_, layout⟩ := Undo.encode_layout bound
  have nonempty : 0 < undo.length := by rw [layout.length]; omega
  obtain ⟨held, checked, bytes⟩ := activation_bytes e nonempty h ack
  refine ⟨held, checked, bytes, ?_⟩
  rw [(staged_bytes e h).2.1, bytes, bound]

end Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Activation
