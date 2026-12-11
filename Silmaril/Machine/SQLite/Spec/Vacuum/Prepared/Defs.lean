module

public import Silmaril.Machine.SQLite.Spec.Vacuum.Activation.Defs

/-! Immutable input for a proof-facing rollback controller. The stateful
callback and observations model a host. This module performs no I/O. -/
public section
namespace Silmaril.Machine.SQLite.Spec.Vacuum.Prepared

open Silmaril.Formats Silmaril.Formats.Sqlite.Vacuum

/-- Every input carries the exact binding required by the activation contract. -/
structure Input where
  private mk ::
  source : Bytes
  sector : Nat
  nonce : UInt32
  undo : Bytes
  encoded : Undo.encode? source sector nonce = some undo

/-- Encode once. There is no argument for a caller-supplied journal. -/
def prepare? (source : Bytes) (sector : Nat) (nonce : UInt32) : Option Input :=
  match h : Undo.encode? source sector nonce with
  | none => none
  | some undo => some ⟨source, sector, nonce, undo, h⟩

/-- Preparation has exactly the encoder’s refusals and successful bytes. -/
theorem prepare_map (source : Bytes) (sector : Nat) (nonce : UInt32) :
    (prepare? source sector nonce).map Input.undo = Undo.encode? source sector nonce := by
  unfold prepare?
  split <;> simp_all

theorem prepare_args {source : Bytes} {sector : Nat} {nonce : UInt32} {p : Input}
    (h : prepare? source sector nonce = some p) :
    p.source = source ∧ p.sector = sector ∧ p.nonce = nonce := by
  unfold prepare? at h
  split at h <;> cases h
  exact ⟨rfl, rfl, rfl⟩

/-- Give every callback the same input. At the source check, require the
observed pre-call bytes to match as well as a positive host reply. Always
retain the post-call state, including on refusal. -/
@[expose] def perform {σ : Type} (p : Input) (v : Activation.Observations σ)
    (host : Input → Rollback.Op → StateM σ Bool) (op : Rollback.Op) : StateM σ Bool :=
  fun s =>
    let reply := host p op s
    if op = .checkSource then (reply.1 && v.database s == p.source, reply.2)
    else reply

/-- Delegate the complete schedule and failure handling to the existing controller. -/
@[expose] def run {σ : Type} (p : Input) (v : Activation.Observations σ)
    (host : Input → Rollback.Op → StateM σ Bool) : StateM σ (Except Rollback.Op Unit) :=
  Rollback.run (perform p v host)

end Silmaril.Machine.SQLite.Spec.Vacuum.Prepared
