module

public import Silmaril.Machine.BPF.SpecialMaps.Config

/-! Object-local values, attachment-owned buffers, struct-ops lifecycle and arena page ownership. -/

@[expose] public section

namespace Silmaril.Machine.BPF.SpecialMaps

open Maps (Bytes Spec Table u64)


namespace Storage

/-- Keyed by resolved owner identity, independent of descriptor aliases. -/
def update (xs : Table Bytes) (owner : UInt64) (v : Bytes) (flags : UInt64) :
    Result (Table Bytes) := do
  fromMaps (Maps.hashCheck (Table.get xs (u64 owner)).isSome 0 1 flags)
  return Table.put xs (u64 owner) v

/-- Helper GET. CREATE initializes only on a miss. Observe a snapshot of the
returned pointer. Assume a live eligible owner and no recursive access. -/
def get (s : Spec) (xs : Table Bytes) (owner : UInt64) (init : Option Bytes)
    (flags : UInt64) : Table Bytes × Option Bytes :=
  if flags > 1 then (xs, none) else
  match Table.get xs (u64 owner) with
  | some v => (xs, some v)
  | none =>
    let v := init.getD (List.replicate s.valueSize.toNat 0)
    if flags == 1 && v.length == s.valueSize.toNat then
      (Table.put xs (u64 owner) v, some v)
    else (xs, none)

def delete (xs : Table Bytes) (owner : UInt64) : Result (Table Bytes) :=
  if (Table.get xs (u64 owner)).isNone then .error (.common .noent)
  else .ok (Table.remove xs (u64 owner))

/-- Deprecated storage uses a cgroup inode ID and optionally an attach
type. Ignore the four bytes of C tail padding. -/
def attachment (k : Bytes) : Bytes :=
  if k.length == 16 then k.take 12 ++ Maps.u32 0 else k

def width (s : Spec) (cpus : Nat) : Nat :=
  if s.kind == .percpuCgroupStorageDeprecated then Maps.stride s.valueSize.toNat * cpus
  else s.valueSize.toNat

/-- External attachment supplies the lifetime. Reattaching a shared key
preserves the existing value. Detach of the last owner uses Table.remove. -/
def attach (s : Spec) (cpus : Nat) (xs : Table Bytes) (k : Bytes) : Table Bytes :=
  let a := attachment k
  if (Table.get xs a).isSome then xs
  else Table.put xs a (List.replicate (width s cpus) 0)

def replace (xs : Table Bytes) (k v : Bytes) (flags : UInt64) : Result (Table Bytes) :=
  if flags != 0 && flags != 2 then .error (.common .invalid)
  else if (Table.get xs (attachment k)).isNone then .error (.common .noent)
  else .ok (Table.put xs (attachment k) v)

def current (s : Spec) (xs : Table Bytes) (k : Bytes) (cpu : Nat) : Option Bytes := do
  let v ← Table.get xs (attachment k)
  if s.kind != .percpuCgroupStorageDeprecated then return v
  let off := cpu * Maps.stride s.valueSize.toNat
  if off ≥ v.length then none else some ((v.drop off).take s.valueSize.toNat)

end Storage

/-- Opaque, already validated struct-ops description. Registration succeeds
by assumption. Link-based preparation stops at READY. -/
inductive Ops where
  | init | ready (value : Bytes) | inUse (value : Bytes) | toBeFree (value : Bytes)
  deriving DecidableEq, Repr

def Ops.install (o : Ops) (link : Bool) (key : UInt32) (value : Bytes)
    (flags : UInt64) : Result Ops :=
  if flags != 0 then .error (.common .invalid)
  else if key != 0 then .error (.common .tooBig)
  else if o != .init then .error .busy
  else .ok (if link then .ready value else .inUse value)

def Ops.unregister (o : Ops) (link : Bool) : Result Ops :=
  if link then .error .opNotSupp else
  match o with
  | .inUse v => .ok (.toBeFree v)
  | .toBeFree _ => .error .inProgress
  | _ => .error (.common .noent)

structure Arena where
  base : UInt64
  pages : Nat
  live : List Nat := []
  deriving DecidableEq, Repr

/-- Mathematical page claims by relative page index. -/
def Arena.claim (a : Arena) (i count : Nat) : Option Arena :=
  if count == 0 || i + count > a.pages || a.live.any (fun j => i ≤ j && j < i + count)
  then none else some { a with live := List.range' i count ++ a.live }

def Arena.release (a : Arena) (i count : Nat) : Arena :=
  { a with live := a.live.filter fun j => j < i || i + count ≤ j }

end Silmaril.Machine.BPF.SpecialMaps
