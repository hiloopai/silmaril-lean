module

public import Silmaril.Machine.BPF.Maps.Defs

/-! A single process with map FDs as the only strong references.
IDs and descriptors are fresh and monotone in this allocation profile. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Syscall

open Maps

/-- Every present byte is initialized, readable and writable. -/
abbrev Memory := Nat → Option UInt8

namespace Memory

def empty : Memory := fun _ => none

def read (mem : Memory) (addr : UInt64) (n : Nat) : Option Bytes := do
  guard (addr != 0 && addr.toNat + n ≤ 2^64)
  (List.range n).mapM fun i => mem (addr.toNat + i)

/-- Install a region, including previously unmapped bytes. -/
def install (mem : Memory) (a : Nat) (bs : Bytes) : Memory :=
  fun i => if a ≤ i && i < a + bs.length then bs[i - a]? else mem i

/-- Copies are all-or-nothing per span in this profile. -/
def write (mem : Memory) (addr : UInt64) (bs : Bytes) : Option Memory :=
  if (mem.read addr bs.length).isSome then some (mem.install addr.toNat bs) else none

end Memory

def atIndex (base : UInt64) (n width : Nat) : UInt64 :=
  let a := base.toNat + n * width
  if base == 0 || a ≥ 2^64 then 0 else a.toUInt64

inductive Access where
  | rw | ro | wo
  deriving DecidableEq, Repr

/-- BPF_F_RDONLY and BPF_F_WRONLY are distinct from program flags. -/
def Access.ofFlags : UInt32 → Option Access
  | 0 => some .rw
  | 8 => some .ro
  | 16 => some .wo
  | _ => none

structure Fd where
  id : UInt32
  access : Access
  deriving DecidableEq, Repr

structure Store where
  maps : List (UInt32 × State) := []
  fds : List (UInt32 × Fd) := []
  nextFd : UInt32 := 3
  freshId : UInt32 := 1
  deriving DecidableEq, Repr

namespace Store

def resolve (s : Store) (fd : UInt32) : Option (Fd × State) := do
  let ref ← s.fds.lookup fd
  return (ref, ← s.maps.lookup ref.id)

/-- Replace the object in place. All descriptors still name the same ID. -/
def save (s : Store) (id : UInt32) (m : State) : Store :=
  { s with maps := s.maps.map fun p => if p.1 = id then (id, m) else p }

def attach (s : Store) (ref : Fd) : Result (Store × UInt32) :=
  if s.nextFd ≥ 0x7fffffff then .error .outside
  else .ok ({ s with fds := (s.nextFd, ref) :: s.fds, nextFd := s.nextFd + 1 }, s.nextFd)

def create (s : Store) (c : Create) (cpus : Nat) : Result (Store × UInt32) := do
  let flags := c.fields.mapFlags
  let some access := Access.ofFlags (flags &&& 24) | throw .invalid
  let m ← ({ c with fields.mapFlags := flags &&& (~~~24) } : Create).initial cpus
  if s.freshId ≥ 0x7fffffff then throw .outside
  let t := { s with maps := (s.freshId, m) :: s.maps, freshId := s.freshId + 1 }
  t.attach ⟨s.freshId, access⟩

def nextId (s : Store) (admin : Bool) (start : UInt32) : Result UInt32 :=
  if start ≥ 0x7fffffff then .error .invalid
  else if !admin then .error .perm
  else match ((s.maps.map Prod.fst).filter (· > start)).min? with
    | none => .error .noent
    | some id => .ok id

def openId (s : Store) (admin : Bool) (id flags : UInt32) : Result (Store × UInt32) := do
  if flags &&& (~~~24) != 0 then throw .invalid
  if !admin then throw .perm
  let some access := Access.ofFlags flags | throw .invalid
  if (s.maps.lookup id).isNone then throw .noent
  s.attach ⟨id, access⟩

/-- Auxiliary FD operations, outside the bpf command namespace. -/
def dup (s : Store) (fd : UInt32) : Result (Store × UInt32) := do
  let some ref := s.fds.lookup fd | throw .badFd
  s.attach ref

def close (s : Store) (fd : UInt32) : Result Store := do
  let some ref := s.fds.lookup fd | throw .badFd
  let fds := s.fds.filter (·.1 != fd)
  let maps := if fds.any (·.2.id == ref.id) then s.maps else s.maps.filter (·.1 != ref.id)
  return { s with fds, maps }

end Store

/-- Bucket assignment is a platform input, normalized to a power-of-two
bucket count. It must be stable for the lifetime of a hash map. -/
structure Platform where
  cpus : Nat
  admin : Bool
  bucket : UInt32 → Bytes → Nat

end Silmaril.Machine.BPF.Syscall
