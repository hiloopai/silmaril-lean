module

import Silmaril.Machine.MemInterface.V2.X86.Bridge.Defs
import Silmaril.X86.MemoryModel.Tso.Thms

/-!
# V2 × x86-TSO per-command bridge: proofs

Proofs backing `Silmaril.Machine.MemInterface.V2.X86.Bridge.Thms`.
-/

namespace Silmaril.Machine.MemInterface.V2.X86.Bridge.Proofs

open Silmaril.X86.MemoryModel.Tso
open Silmaril.Machine.MemInterface.V2.X86
open Silmaril.Machine.MemInterface.V2.X86.Bridge

/-! ## Conversion roundtrips -/

theorem uInt8ToByte_byteToUInt8 (b : Byte) : uInt8ToByte (byteToUInt8 b) = b := rfl

theorem byteToUInt8_uInt8ToByte (u : UInt8) : byteToUInt8 (uInt8ToByte u) = u := rfl

theorem readResultToBytes_length (n : Nat) (r : V2.ReadResult n 0) :
    (readResultToBytes n r).length = n := List.length_ofFn

theorem dataToBytes_length (n : Nat) (data : Fin n → UInt8) :
    (dataToBytes n data).length = n := List.length_ofFn

/-- `bytesToReadResult` and `readResultToBytes` are mutually inverse at `nt = 0`. -/
theorem readResult_roundtrip (n : Nat) (r : V2.ReadResult n 0) :
    bytesToReadResult (readResultToBytes n r) (readResultToBytes_length n r) = r := by
  simp only [bytesToReadResult, readResultToBytes]
  obtain ⟨bytes, tags⟩ := r
  congr 1
  · funext i
    rw [List.get_eq_getElem, List.getElem_ofFn]
    rfl
  · funext i; exact i.elim0

/-! ## x86-TSO read-view on the embedded state -/

/-- On the `xembed` state (all buffers empty), the TSO read view equals memory. -/
theorem readView_xembed {Tid : Type} (m : Mem) (t : Tid) (a n : Nat) :
    readView (xembed m) t a n = readMem m a n := by
  have hvm : viewMem (xembed m : XState Tid) t = m := by
    funext x; simp [viewMem, xembed, readBufByte]
  simp [readView, hvm]

/-! ## Helper: TSO step on empty buffers -/

/-- After a TSO store from an empty-buffer state, flushing once restores to `xembed (writeMem m a bs)`. -/
theorem xembed_store_flush {Tid : Type} [DecidableEq Tid] (m : Mem) (t : Tid) (a : Nat)
    (bs : List Byte) :
    XFlushes (enqueue (xembed m) t a bs) (xembed (writeMem m a bs)) := by
  apply Relation.ReflTransGen.single
  have oldest : (enqueue (xembed m) t a bs).buffer t = [(a, bs)] := by
    simp [enqueue, xembed, Function.update]
  have step := XFlush.head (enqueue (xembed m) t a bs) t a bs [] oldest
  convert step using 1
  simp only [xembed, XState.mk.injEq]
  constructor
  · -- memory: writeMem m a bs = writeMem (enqueue ...).memory a bs
    simp [enqueue]
  · -- buffer: fun _ => [] = Function.update (Function.update (fun _ => []) t [(a,bs)]) t []
    funext x
    simp only [enqueue, List.nil_append, Function.update_idem]
    by_cases hx : x = t
    · subst hx; simp
    · simp [Function.update_of_ne hx]

/-- A TSO store from `xembed m` reaches `xembed (writeMem m a bs)` via `XWeakStep`. -/
theorem xWeakStep_store_xembed {Tid : Type} [DecidableEq Tid] (m : Mem) (t : Tid) (a : Nat)
    (bs : List Byte) :
    XWeakStep (xembed m) (.store t a bs) (xembed (writeMem m a bs)) :=
  ⟨xembed m, enqueue (xembed m) t a bs,
   Relation.ReflTransGen.refl, XStep.store (xembed m) t a bs,
   xembed_store_flush m t a bs⟩

/-- A TSO load from `xembed m` succeeds when memory holds the bytes. -/
theorem xWeakStep_load_xembed {Tid : Type} [DecidableEq Tid] (m : Mem) (t : Tid) (a : Nat)
    (bs : List Byte) (h : readMem m a bs.length = some bs) :
    XWeakStep (xembed m) (.load t a bs) (xembed m) :=
  ⟨xembed m, xembed m,
   Relation.ReflTransGen.refl,
   XStep.load (xembed m) t a bs (by rwa [readView_xembed]),
   Relation.ReflTransGen.refl⟩

/-! ## SC handler unfoldings -/

theorem scHandler_read_ok {Tid : Type} (t : Tid) (n : Nat)
    (req : V2.MemRequest n 0 64 Unit X86AccessDescriptor)
    (hstand : req.accessKind.isStandalone = true) (m m' : Mem) (r : V2.ReadResult n 0) :
    scHandler t (.read n 0 req) m (.ok r) m' ↔
      m' = m ∧ readMem m req.address.toNat n = some (readResultToBytes n r) := by
  constructor
  · intro ⟨hm', _, hdata⟩; exact ⟨hm', hdata⟩
  · intro ⟨hm', hdata⟩; exact ⟨hm', hstand, hdata⟩

theorem scHandler_read_abort {Tid : Type} (t : Tid) (n : Nat)
    (req : V2.MemRequest n 0 64 Unit X86AccessDescriptor)
    (hstand : req.accessKind.isStandalone = true) (m m' : Mem) :
    scHandler t (.read n 0 req) m (.error ()) m' ↔
      m' = m ∧ readMem m req.address.toNat n = none := by
  constructor
  · intro ⟨hm', _, hdata⟩; exact ⟨hm', hdata⟩
  · intro ⟨hm', hdata⟩; exact ⟨hm', hstand, hdata⟩

theorem scHandler_write {Tid : Type} (t : Tid) (n : Nat)
    (req : V2.MemRequest n 0 64 Unit X86AccessDescriptor) (data : Fin n → UInt8)
    (tags : Fin 0 → Bool) (hstand : req.accessKind.isStandalone = true) (m m' : Mem) :
    scHandler t (.write n 0 req data tags) m (.ok ()) m' ↔
      m' = writeMem m req.address.toNat (dataToBytes n data) := by
  constructor
  · intro ⟨_, _, hm'⟩; exact hm'
  · intro hm'; exact ⟨hstand, rfl, hm'⟩

theorem scHandler_mfence {Tid : Type} (t : Tid) (m m' : Mem) :
    scHandler t (.barrier .mfence) m () m' ↔ m' = m := by
  constructor
  · intro h; cases h; rfl
  · intro h; exact h ▸ .fence m t

/-! ## x86-TSO handler unfoldings -/

theorem xTsoHandler_read_ok {Tid : Type} [DecidableEq Tid] (t : Tid) (n : Nat)
    (req : V2.MemRequest n 0 64 Unit X86AccessDescriptor)
    (hstand : req.accessKind.isStandalone = true)
    (s s' : XState Tid) (r : V2.ReadResult n 0) :
    xTsoHandler t (.read n 0 req) s (.ok r) s' ↔
      XWeakStep s (.load t req.address.toNat (readResultToBytes n r)) s' := by
  constructor
  · intro ⟨_, h⟩; exact h
  · intro h; exact ⟨hstand, h⟩

theorem xTsoHandler_read_abort {Tid : Type} [DecidableEq Tid] (t : Tid) (n : Nat)
    (req : V2.MemRequest n 0 64 Unit X86AccessDescriptor)
    (hstand : req.accessKind.isStandalone = true) (s s' : XState Tid) :
    xTsoHandler t (.read n 0 req) s (.error ()) s' ↔
      readView s t req.address.toNat n = none ∧ s' = s := by
  constructor
  · intro ⟨_, h⟩; exact h
  · intro h; exact ⟨hstand, h⟩

theorem xTsoHandler_write {Tid : Type} [DecidableEq Tid] (t : Tid) (n : Nat)
    (req : V2.MemRequest n 0 64 Unit X86AccessDescriptor) (data : Fin n → UInt8)
    (tags : Fin 0 → Bool) (hstand : req.accessKind.isStandalone = true) (s s' : XState Tid) :
    xTsoHandler t (.write n 0 req data tags) s (.ok ()) s' ↔
      XWeakStep s (.store t req.address.toNat (dataToBytes n data)) s' := by
  constructor
  · intro ⟨_, _, h⟩; exact h
  · intro h; exact ⟨hstand, rfl, h⟩

theorem xTsoHandler_mfence {Tid : Type} [DecidableEq Tid] (t : Tid) (s s' : XState Tid) :
    xTsoHandler t (.barrier .mfence) s () s' ↔ XWeakStep s (.fence t) s' := by
  constructor
  · intro h; exact h
  · intro h; exact h

/-! ## SC → x86-TSO embedding per command -/

/-- Any SC handler step embeds into an x86-TSO handler step from the `xembed`-lifted state.

Per-command analogue of `of_sc_x`: for every command and reply the SC model supports,
the TSO model (from the embedded empty-buffer state) supports it too. -/
theorem sc_to_tso_handler {Tid : Type} [DecidableEq Tid] (t : Tid)
    (cmd : V2.Cmd x86Config) (m m' : Mem) (reply : V2.Reply x86Config cmd)
    (h : scHandler t cmd m reply m') :
    xTsoHandler t cmd (xembed m) reply (xembed m') := by
  match cmd with
  | .read n 0 req =>
      obtain ⟨hm', hstand, hdata⟩ := h
      rw [hm']
      match reply with
      | .ok r =>
          exact ⟨hstand, xWeakStep_load_xembed m t req.address.toNat _
            (by rwa [readResultToBytes_length])⟩
      | .error () =>
          exact ⟨hstand, by rwa [readView_xembed], rfl⟩
  | .read _ (_ + 1) _ => exact h.elim
  | .write n 0 req data tags =>
      obtain ⟨hstand, hrep, hm'⟩ := h
      subst hm'
      exact ⟨hstand, hrep, xWeakStep_store_xembed m t req.address.toNat _⟩
  | .write _ (_ + 1) _ _ _ => exact h.elim
  | .barrier .mfence =>
      -- SCStep.fence: m' = m; XWeakStep.fence from empty buffer
      cases h
      exact ⟨xembed m, xembed m,
             Relation.ReflTransGen.refl,
             XStep.fence (xembed m) t rfl,
             Relation.ReflTransGen.refl⟩
  | .barrier .lfence => exact h.elim
  | .barrier .sfence => exact h.elim

end Silmaril.Machine.MemInterface.V2.X86.Bridge.Proofs
