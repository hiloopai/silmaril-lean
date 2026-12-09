module

public import Silmaril.Machine.BPF.Maps.Model

/-! One resolved map handle, successful copies out, and a fixed set of
possible CPUs. Calls describe pure transitions and never access OS memory. -/

@[expose] public section

namespace Silmaril.Machine.BPF.Maps

inductive Helper where
  | lookup (key : Bytes)
  | update (key value : Bytes) (flags : UInt64)
  | delete (key : Bytes)
  | push (value : Bytes) (flags : UInt64)
  | pop | peek
  | lookupCpu (key : Bytes) (cpu : UInt32)
  deriving DecidableEq, Repr

def Helper.id : Helper → UInt32
  | .lookup _ => 1
  | .update .. => 2
  | .delete _ => 3
  | .push .. => 87
  | .pop => 88
  | .peek => 89
  | .lookupCpu .. => 195

/-- A symbolic pointer into the selected map, observable only in the
returning state. This carries no guarantee of identity across updates. -/
structure ValueRef where
  key : Bytes
  lane : Nat
  deriving DecidableEq, Repr

def ValueRef.read (p : ValueRef) (m : State) : Option Bytes :=
  (m.view p.key).bind fun vs => vs[p.lane]?

inductive HelperReply where
  | pointer (ref : Option ValueRef)
  | success
  | copied (value : Bytes)
  deriving DecidableEq, Repr

def State.pointer (m : State) (k : Bytes) (i : Nat) : Option ValueRef :=
  let p : ValueRef := ⟨k, i⟩
  if (p.read m).isSome then some p else none

def State.updateLane (m : State) (k : Bytes) (i : Nat) (v : Bytes)
    (flags : UInt64) : Result State :=
  let old := (m.view k).getD m.zeroSlots
  if i >= old.length then .error .outside else m.put k (old.set i v) flags

/-- Helper inputs are already read from program memory. Freeze only
restricts userspace writes. A failed pointer lookup returns NULL. -/
def State.helper (m : State) (cpu : Nat) (h : Helper) : Result (State × HelperReply) := do
  if cpu >= m.cpus then throw .outside
  let i := if m.spec.perCpu then cpu else 0
  match h with
  | .lookup k =>
    if m.spec.isSequence then throw .outside
    return (m, .pointer (m.pointer k i))
  | .lookupCpu k n =>
    if !m.spec.perCpu then throw .outside
    return (m, .pointer (m.pointer k n.toNat))
  | .update k v flags => return (← m.updateLane k i v flags, .success)
  | .delete k => return (← m.delete k, .success)
  | .push v flags => return (← m.push v flags, .success)
  | .peek | .pop =>
    let (m', v) ← m.peekPop (h == .pop)
    return (m', .copied v)

/-- Supply the readable bytes for a requested address and byte count. -/
abbrev Read := UInt64 → Nat → Option Bytes

def copyIn (read : Read) (addr : UInt64) (n : Nat) : Result Bytes :=
  if n == 0 then if addr == 0 then .ok [] else .error .invalid
  else if addr == 0 then .error .fault
  else match read addr n with
    | some bs => if bs.length == n then .ok bs else .error .fault
    | none => .error .fault

def State.bufferSize (m : State) : Nat :=
  if m.spec.perCpu then stride m.width * m.cpus else m.width

def State.updateBuffer (m : State) (k v : Bytes) (flags : UInt64) : Result State :=
  if m.spec.isSequence then m.push v flags
  else if v.length != m.bufferSize then .error .outside
  else m.put k (if m.spec.perCpu then unpack m.width m.cpus v else [v]) flags

def State.readBuffer (m : State) (k : Bytes) (remove : Bool) : Result (State × Bytes) := do
  if m.spec.isSequence then return ← m.peekPop remove
  if remove && !m.spec.isHash then throw .notSupp
  let some vs := m.view k | throw .noent
  let v := if m.spec.perCpu then pack m.width vs else vs.flatten
  let m' ← if remove then m.delete k else pure m
  return (m', v)

/-- A successful element syscall returns zero and at most one copy-out. -/
structure Reply where
  state : State
  write : Option (UInt64 × Bytes) := none
  deriving DecidableEq, Repr

/-- Assume a single open, initially read/write FD and valid output buffers.
Creation is `Create.initial`; batch and object-ID operations are ABI-only. -/
def State.syscall (m : State) (fd : UInt32) (read : Read) (a : Attr) : Result Reply := do
  let check := fun (target : UInt32) (writing : Bool) =>
    if fd != target then .error .badFd
    else if writing && m.frozen then .error .perm
    else (.ok () : Result Unit)
  let key := fun addr => copyIn read addr m.spec.keySize.toNat
  match a with
  | .lookup e | .lookupDelete e =>
    let remove := a.cmd == 21
    check e.fd remove
    if e.flags != 0 then throw .invalid
    let (m', v) ← m.readBuffer (← key e.key) remove
    return ⟨m', some (e.value, v)⟩
  | .update e =>
    check e.fd true
    let k ← key e.key
    let v ← copyIn read e.value m.bufferSize
    return ⟨← m.updateBuffer k v e.flags, none⟩
  | .delete target addr =>
    check target true
    return ⟨← m.delete (← key addr), none⟩
  | .nextKey target addr out =>
    check target false
    let current ← if addr == 0 then pure none else some <$> key addr
    return ⟨m, some (out, ← m.nextKey current)⟩
  | .freeze target =>
    check target true
    return ⟨{ m with frozen := true }, none⟩
  | _ => throw .outside

def State.syscallBytes (m : State) (fd : UInt32) (read : Read) (cmd : UInt32)
    (bs : Bytes) : Result Reply :=
  match Attr.decode cmd bs with
  | some a => m.syscall fd read a
  | none => .error .outside

end Silmaril.Machine.BPF.Maps
