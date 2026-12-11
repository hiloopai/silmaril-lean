module

public import Silmaril.Machine.SQLite.Spec.Vacuum.Activation.Defs
public import Silmaril.Machine.SQLite.Spec.Vacuum.Playback.Thms
import Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Activation

public section
namespace Silmaril.Machine.SQLite.Spec.Vacuum.Activation

open Silmaril.Formats Silmaril.Formats.Sqlite.Vacuum Silmaril.Formats.Sqlite.Vacuum.Rollback

variable {σ : Type} {v : Observations σ} {perform : Op → StateM σ Bool}
  {source undo : Bytes} {start staged active : σ}

/-- The actual controller issues activation only after successful staging.
A negative activation reply returns the host state without executing the suffix. -/
theorem activation_cut (perform : Op → StateM σ Bool) (start : σ) :
    run perform start =
      match execute perform stage start with
      | (.error op, stopped) => (.error op, stopped)
      | (.ok (), ready) =>
        let reply := perform .activate ready
        if reply.1 then execute perform (arm.tail ++ replace ++ commit) reply.2
        else (.error .activate, reply.2) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Activation.activation_cut perform start

/-- The host may have changed the journal before reporting failure. -/
theorem failed_activation (h : execute perform stage start = (.ok (), staged))
    {after : σ} (failed : perform .activate staged = (false, after)) :
    run perform start = (.error .activate, after) ∧ Op.activate.failure = .inspectJournal := by
  rw [activation_cut, h]
  simp [failed, Op.failure]

/-- A stale comparison under the acknowledged lock stops before journal creation. -/
theorem stale_source (e : Effects v perform source undo) {locked : σ}
    (lock : perform .lock start = (true, locked)) (stale : v.database locked ≠ source) :
    run perform start = (.error .checkSource, (perform .checkSource locked).2) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Activation.stale_source e lock stale

/-- When activation is requested, the locked source has been checked and
the staged journal still has byte zero cleared. -/
theorem staged_bytes (e : Effects v perform source undo)
    (h : execute perform stage start = (.ok (), staged)) :
    let locked := (perform .lock start).2
    v.held locked ∧ v.database locked = source ∧
    v.held staged ∧ v.database staged = source ∧ v.journal staged = some (inactive undo) :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Activation.staged_bytes e h

/-- An acknowledged one-byte update reassembles any nonempty supplied undo. -/
theorem activation_bytes (e : Effects v perform source undo) (nonempty : 0 < undo.length)
    (h : execute perform stage start = (.ok (), staged))
    (ack : perform .activate staged = (true, active)) :
    v.held active ∧ v.database active = source ∧ v.journal active = some undo :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Activation.activation_bytes e nonempty h ack

variable {sector : Nat} {nonce : UInt32}

/-- Under the host effects, the exact missing premise is the binding between
the two immutable inputs. The controller does not enforce this binding. -/
theorem provenance_iff (e : Effects v perform source undo) (nonempty : 0 < undo.length)
    (h : execute perform stage start = (.ok (), staged))
    (ack : perform .activate staged = (true, active)) :
    Undo.encode? (v.database (perform .lock start).2) sector nonce = v.journal active ↔
      Undo.encode? source sector nonce = some undo := by
  rw [(staged_bytes e h).2.1, (activation_bytes e nonempty h ack).2.2]

/-- The journal immediately after acknowledged activation is the encoding
of the bytes observed under lock at the source comparison. -/
theorem activated (e : Effects v perform source undo)
    (bound : Undo.encode? source sector nonce = some undo)
    (h : execute perform stage start = (.ok (), staged))
    (ack : perform .activate staged = (true, active)) :
    v.held active ∧ v.database active = source ∧ v.journal active = some undo ∧
      Undo.encode? (v.database (perform .lock start).2) sector nonce = v.journal active :=
  Silmaril.Proofs.Machine.SQLite.Spec.Vacuum.Activation.activated e bound h ack

/-- If the observed journal is intact and the abstract playback operations
complete, the result equals the database at the locked comparison. -/
theorem restored (e : Effects v perform source undo)
    (bound : Undo.encode? source sector nonce = some undo)
    (h : execute perform stage start = (.ok (), staged))
    (ack : perform .activate staged = (true, active))
    {observed working result : Bytes} (intact : v.journal active = some observed)
    (played : Playback.run? observed working = some result) :
    result = v.database (perform .lock start).2 := by
  have encoded := (activated e bound h ack).2.2.2.trans intact
  exact Option.some.inj (played.symm.trans (Playback.run_encode encoded working))

end Silmaril.Machine.SQLite.Spec.Vacuum.Activation
