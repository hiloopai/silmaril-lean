module

public import Silmaril.Machine.SQLiteCSL.Buffer.Defs

import Silmaril.Proofs.Machine.SQLiteCSL.Buffer.Client

public section
namespace Silmaril.Machine.SQLiteCSL.Buffer

open Silmaril.Machine.MemInterface.V2.Sail
open Silmaril.Logic.Separation
open Silmaril.SSA.SeparationInstitution (Process)
open Silmaril.Machine.SQLiteCSL

theorem apply_rule {C : Type} (op : Action C) (l : Mutex.Lock Box) (L : Set R.carrier)
    (t i n : Nat) (P Q : Box → Prop)
    (ok : ∀ s b c, s.owners l.key = some t → P b → ∃ u, op s b c = some u ∧ Q u) :
    (applyAt l.key t i op).Triple (Mutex.bank l L)
      (R.sep (Mutex.ticket l t (n+1)) (owns i P))
      (fun _ => R.sep (Mutex.ticket l t (n+1)) (owns i Q)) :=
  Proofs.Machine.SQLiteCSL.Buffer.apply_rule op l L t i n P Q ok

theorem release_result (b : Box) (hb : b.ready) :
    ∃ h, Alloc.release b.heap b.ptr = (.ok (), h) ∧ h.table.Valid ∧
      (∀ r, b.ptr = some r → h.table.Dead r.generation) :=
  Proofs.Machine.SQLiteCSL.Buffer.release_result b hb

theorem resize_result (b : Box) (hb : b.ready) (n : Nat) (c : Alloc.Choice) :
    let a := (Alloc.Policy.sqlite.select n c).layout
    ∃ r h, Alloc.resize b.heap b.ptr n a = (.ok r, h) ∧ Resized n b (stage n b r h) :=
  Proofs.Machine.SQLiteCSL.Buffer.resize_result b hb n c

theorem resize_normal (n : BitVec 64) (s : SQLiteMutex.State Nat)
    (b : Box) (hb : b.ready) (c : Alloc.Choice) :
    ∃ u, resize n s b c = some u ∧ Resized n.toNat b u :=
  Proofs.Machine.SQLiteCSL.Buffer.resize_normal n s b hb c

theorem release_normal (s : SQLiteMutex.State Nat) (b : Box) (hb : b.ready) :
    ∃ u, release s b () = some u ∧ u.ready ∧ u.ptr = none ∧
      ∀ r, b.ptr = some r → u.heap.table.Dead r.generation :=
  Proofs.Machine.SQLiteCSL.Buffer.release_normal s b hb

theorem realloc64 (n : BitVec 64) (b : Box) (hb : b.ready)
    (l : Mutex.Lock Box) (L : Set R.carrier) (t i d : Nat) :
    (applyAt l.key t i (resize n)).Triple (Mutex.bank l L)
      (R.sep (Mutex.ticket l t (d+1)) (owns i (· = b)))
      (fun _ => R.sep (Mutex.ticket l t (d+1)) (owns i (Resized n.toNat b))) :=
  Proofs.Machine.SQLiteCSL.Buffer.realloc64 n b hb l L t i d

theorem guarded_update {C : Type} (op : Action C) (l : Mutex.Lock Box) (t i : Nat)
    (P : Box → Prop)
    (ok : ∀ s b c, s.owners l.key = some t → P b → ∃ u, op s b c = some u ∧ P u) :
    (Mutex.critical l t (applyAt l.key t i op)).Triple (Mutex.bank l (owns i P))
      (Mutex.ticket l t 0) (fun _ => Mutex.ticket l t 0) :=
  Proofs.Machine.SQLiteCSL.Buffer.guarded_update op l t i P ok

theorem guarded_resize (n : BitVec 64) (l : Mutex.Lock Box) (t i : Nat) :
    (Mutex.critical l t (applyAt l.key t i (resize n))).Triple (Mutex.bank l (owns i Box.ready))
      (Mutex.ticket l t 0) (fun _ => Mutex.ticket l t 0) :=
  Proofs.Machine.SQLiteCSL.Buffer.guarded_resize n l t i

theorem guarded_free (l : Mutex.Lock Box) (t i : Nat) :
    (Mutex.critical l t (applyAt l.key t i release)).Triple (Mutex.bank l (owns i Box.ready))
      (Mutex.ticket l t 0) (fun _ => Mutex.ticket l t 0) :=
  Proofs.Machine.SQLiteCSL.Buffer.guarded_free l t i

theorem initial_pair (l : Mutex.Lock Box) (t u i : Nat) (s : SQLiteMutex.State Nat)
    (idle : s.slot l.key = .idle l.kind) (diff : t ≠ u) (low : i < l.base)
    (b : Box) (h : b.ready) :
    ∃ w, w ∈ R.sep (R.sep (Mutex.ticket l t 0) (Mutex.ticket l u 0))
      (Mutex.bank l (owns i Box.ready) s) :=
  Proofs.Machine.SQLiteCSL.Buffer.initial_pair l t u i s idle diff low b h

/-- Racing callers serialize through the bank. The original pointer is
looked up inside the critical section on both paths. -/
theorem resize_and_free (n : BitVec 64) (l : Mutex.Lock Box) (t u i : Nat) :
    ((Mutex.critical l t (applyAt l.key t i (resize n))).forkJoin
      (Mutex.critical l u (applyAt l.key u i release))).Triple
      (Mutex.bank l (owns i Box.ready)) (R.sep (Mutex.ticket l t 0) (Mutex.ticket l u 0))
      (fun _ => R.sep (Mutex.ticket l t 0) (Mutex.ticket l u 0)) :=
  (guarded_resize n l t i).forkJoin (guarded_free l u i)

theorem Institution.satisfied (n : BitVec 64) (l : Mutex.Lock Box) (t u i : Nat) :
    (Institution.contract l t u i).Satisfies (Institution.model n l t u i) :=
  resize_and_free n l t u i

end Silmaril.Machine.SQLiteCSL.Buffer
