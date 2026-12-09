module

public import Silmaril.Machine.BPF.Syscall.Objects

/-! Generic writes commit one element at a time. Array lookups use a
previous-key cursor. Hash lookups consume whole buckets. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Syscall
open Maps

structure Progress where
  map : State
  mem : Memory
  count : Nat
  rc : Option Int := some 0

def mutateOne (m : State) (mem : Memory) (b : Batch) (delete : Bool)
    (i : Nat) : Result State := do
  let key ← copyIn mem.read (atIndex b.keys i m.spec.keySize.toNat) m.spec.keySize.toNat
  if delete then m.delete key else
    let v ← copyIn mem.read (atIndex b.values i m.bufferSize) m.bufferSize
    m.updateBuffer key v b.elemFlags

def mutate (mem : Memory) (b : Batch) (delete : Bool) : Nat → Nat → State → Progress
  | 0, i, m => ⟨m, mem, i, some 0⟩
  | n+1, i, m =>
    match mutateOne m mem b delete i with
    | .error e => ⟨m, mem, i, e.status⟩
    | .ok t => mutate mem b delete n (i+1) t

/-- A copy fault may retain earlier copies. Generic and hash lookup
leave the early zero in attr.count if a row copy fails. -/
def copyRows (b : Batch) (p : Progress) (keys values : Bytes) (rows : Nat) : Progress :=
  match p.mem.write (atIndex b.keys p.count p.map.spec.keySize.toNat) keys with
  | none => { p with count := 0, rc := Error.fault.status }
  | some mem =>
    match mem.write (atIndex b.values p.count p.map.bufferSize) values with
    | none => { p with mem, count := 0, rc := Error.fault.status }
    | some out => { p with mem := out, count := p.count + rows }

/-- Generic lookup writes count before the cursor. Hash lookup reverses
that order. A failed cursor write makes the difference observable. -/
def finish (b : Batch) (p : Progress) (cursor : Bytes) (rc : Option Int) : Progress :=
  if p.map.spec.isArray && p.count == 0 then { p with rc } else
  match p.mem.write b.outBatch cursor with
  | none => { p with rc := Error.fault.status, count := if p.map.spec.isArray then p.count else 0 }
  | some mem => { p with mem, rc }

def arrayLookup (b : Batch) : Nat → Progress → Option Bytes → Progress
  | 0, p, prev => finish b p (prev.getD []) (some 0)
  | n+1, p, prev =>
    match p.map.nextKey prev with
    | .error e => finish b p (prev.getD []) e.status
    | .ok k =>
      match p.map.readBuffer k false with
      | .error e => { p with count := 0, rc := e.status }
      | .ok (_, v) =>
        let t := copyRows b p k v 1
        if t.rc != some 0 then t else arrayLookup b n t (some k)

def bucketCount (m : State) : Nat :=
  if m.capacity ≤ 1 then 1 else 2 ^ ((m.capacity - 1).log2 + 1)

def bucketKeys (m : State) (hash : Bytes → Nat) (i : Nat) : List Bytes :=
  (m.table.map Prod.fst).filter fun k => hash k % bucketCount m == i

/-- Lookup-and-delete removes the entire bucket before copy-out. -/
def takeBucket (remove : Bool) : List Bytes → State → Result (State × Bytes)
  | [], m => .ok (m, [])
  | k :: ks, m => do
    let (t, v) ← m.readBuffer k remove
    let (u, vs) ← takeBucket remove ks t
    return (u, v ++ vs)

/-- Fuel equals the number of buckets remaining. Even a full output
buffer skips empty buckets to find the next cursor or end of map. -/
def hashLookup (b : Batch) (hash : Bytes → Nat) (remove : Bool) :
    Nat → Nat → Progress → Progress
  | 0, i, p => finish b p (little 4 i) Error.noent.status
  | n+1, i, p =>
    let ks := bucketKeys p.map hash i
    if ks.length > b.count.toNat - p.count then
      finish b p (little 4 i) (if p.count == 0 then some (-28) else some 0)
    else if ks.isEmpty then hashLookup b hash remove n (i+1) p
    else match takeBucket remove ks p.map with
      | .error e => { p with rc := e.status }
      | .ok (m, vs) =>
        let t := copyRows b { p with map := m } ks.flatten vs ks.length
        if t.rc != some 0 then t else hashLookup b hash remove n (i+1) t

def lookupBatch (m : State) (mem : Memory) (b : Batch) (hash : Bytes → Nat)
    (remove : Bool) : Progress :=
  let p : Progress := { map := m, mem, count := 0 }
  -- Hash cursors are u32 even when key_size is smaller than four.
  let prev := if b.inBatch == 0 then some none else (mem.read b.inBatch 4).map some
  match prev with
  | none => { p with rc := Error.fault.status }
  | some cursor =>
    if m.spec.isArray then arrayLookup b b.count.toNat p cursor
    else
      let i := unsigned (cursor.getD [])
      if i ≥ bucketCount m then { p with rc := Error.noent.status }
      else hashLookup b hash remove (bucketCount m - i) i p

/-- Called after FD and permission checks. Unsupported operations and
flag errors leave the input count intact. The generic operations in v6.18
do not inspect batch.flags. Plain values cannot take BPF_F_LOCK. -/
def batch (m : State) (mem : Memory) (op : BatchOp) (b : Batch)
    (hash : Bytes → Nat) : Progress :=
  let p : Progress := { map := m, mem, count := b.count.toNat }
  if !(m.spec.isHash || (m.spec.isArray && (op == .lookup || op == .update))) then
    { p with rc := Error.notSupp.status }
  else if b.elemFlags != 0 ||
      (m.spec.isHash && (op == .lookup || op == .lookupDelete) && b.flags != 0) then
    { p with rc := Error.invalid.status }
  else if b.count == 0 then p
  else match op with
    | .update | .delete => mutate mem b (op == .delete) b.count.toNat 0 m
    | .lookup | .lookupDelete => lookupBatch m mem b hash (op == .lookupDelete)

end Silmaril.Machine.BPF.Syscall
