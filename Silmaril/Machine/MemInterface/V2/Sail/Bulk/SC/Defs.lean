module

public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Mutex.Defs

/-! # Ordinary x86-64 Sail bytes, with optional mutex protection -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Bulk.SC

open Silmaril.X86.MemoryModel.Tso V2.X86

variable {T : Type}

/-- A single private object. Even an empty span must start in [lo, hi].
The supplied predicate excludes atomic, volatile or reserved bytes. -/
def privateRegion (lo hi : Nat) (ordinary : Nat → Bool) : Policy :=
  let span := fun x n => decide (lo ≤ x ∧ x+n ≤ hi)
  let plain := fun x n => (List.range n).all fun i => ordinary (x+i)
  { limit := 2^64, readable := span, writable := span,
    access := fun d src n =>
      if plain d n && src.all (fun x => plain x n) then .isolated else .unsupported }

def mapped (h : Mem) (a n : Nat) : Bool :=
  (List.range n).all fun i => (h (a+i)).isSome

/-- Keep the client's object and access policy. Additionally prevent wrap
and refuse to read or create unmapped bytes. -/
def checked (p : Policy) (h : Mem) : Policy where
  limit := min p.limit (2^64)
  readable a n := p.readable a n && mapped h a n
  writable a n := p.writable a n && mapped h a n
  access := p.access

abbrev base (T : Type) : Extension.Model x86Interface T (XEvent T) :=
  ⟨Mem, Control.sc, Control.noEnv⟩

def port (policy : T → Mem → Policy) : Port T Mem (Option Byte) where
  view := id
  replace _ h := h
  readback _ _ := rfl
  unchanged _ := rfl
  overwrite _ _ _ := rfl
  fresh := some
  policy t h := checked (policy t h) h

def model (m : Mask) (policy : T → Mem → Policy) := attach m (base T) (port policy)

abbrev Joint (T : Type) := Mem × Mutex.Locks T Unit

/-- The issuer must also own the designated mutex. Retain the client's
isolation check even for the owner. -/
def lockedPort [DecidableEq T] (key : Nat) (policy : T → Joint T → Policy) :
    Port T (Joint T) (Option Byte) where
  view := Prod.fst
  replace s h := (h, s.2)
  readback _ _ := rfl
  unchanged _ := rfl
  overwrite _ _ _ := rfl
  fresh := some
  policy t s := checked { policy t s with
    access := fun d x n =>
      if s.2.owner key = some t then (policy t s).access d x n else .blocked } s.1

def locked [DecidableEq T] (m : Mask) (key : Nat) (policy : T → Joint T → Policy) :=
  attach m ((combined _ _ _ _ _).obj (Mutex.sc (T := T))) (lockedPort key policy)

/-- One ordinary Sail load (for a copy) followed by one ordinary store.
The issuer and load/store observations use the original SC handler. -/
def iteration (t : T) (d : Nat) (op : Op) (i : Nat) (h u : Mem) : Prop :=
  ∃ b : Byte,
    (match op.source with
     | none => (op.input some).get h i = some b
     | some x => Control.sc t
         (.read 1 0 ⟨readAcc, BitVec.ofNat 64 (x+i), ()⟩)
         (.ok ⟨fun _ => UInt8.ofBitVec b, Fin.elim0⟩) (.load t (x+i) [b]) h h) ∧
    Control.sc t (.write 1 0 ⟨writeAcc, BitVec.ofNat 64 (d+i), ()⟩
      (fun _ => UInt8.ofBitVec b) Fin.elim0) (.ok ()) (.store t (d+i) [b]) h u

/-- A contiguous segment with no intervening environment or other issuer.
Only endpoints are compared to the bulk call. -/
def execution (t : T) (c : Call) (h u : Mem) : Prop :=
  Chain (iteration t c.dst c.op) ((c.op.input some).backward c.dst) 0 c.count h u

end Silmaril.Machine.MemInterface.V2.Sail.Bulk.SC
