module

public import Silmaril.Machine.BPF.Maps.ABI

/-! Sequential maps of plain byte values. Capacity counts keys across CPUs.
The functional observation is `State.view`. See the profile in Maps.md. -/

@[expose] public section

namespace Silmaril.Machine.BPF.Maps

/-- Outside the profile has no Linux error code. -/
inductive Error where
  | outside | perm | noent | tooBig | badFd | fault | exists | invalid | notSupp
  deriving DecidableEq, Repr

def Error.status : Error → Option Int
  | .outside => none
  | .perm => some (-1)
  | .noent => some (-2)
  | .tooBig => some (-7)
  | .badFd => some (-9)
  | .fault => some (-14)
  | .exists => some (-17)
  | .invalid => some (-22)
  | .notSupp => some (-524) -- Linux internal ENOTSUPP

abbrev Result := Except Error

def anyFlag : UInt64 := 0
def noExist : UInt64 := 1
def exist : UInt64 := 2
def lockFlag : UInt64 := 4

def Spec.isArray (s : Spec) : Bool := s.kind == .array || s.kind == .percpuArray
def Spec.isHash (s : Spec) : Bool := s.kind == .hash || s.kind == .percpuHash
def Spec.perCpu (s : Spec) : Bool := s.kind == .percpuArray || s.kind == .percpuHash
def Spec.isSequence (s : Spec) : Bool := s.kind == .queue || s.kind == .stack

/-- Shape checks for six kinds, conditional on successful allocation and
platform size limits. Hash also supports the NO_PREALLOC creation bit. -/
def Spec.check (s : Spec) : Result Unit := do
  if !(s.isHash || s.isArray || s.isSequence) then throw .outside
  if s.flags != 0 && !(s.isHash && s.flags == 1) then throw .outside
  if s.maxEntries == 0 || s.valueSize == 0 then throw .invalid
  if (s.isHash && s.keySize == 0) || (s.isArray && s.keySize != 4) ||
     (s.isSequence && s.keySize != 0) then throw .invalid

abbrev Slots := List Bytes

def stride (size : Nat) : Nat := ((size + 7) / 8) * 8

/-- Userspace slots are in possible-CPU order. Padding is unobserved and
encoded canonically as zero. -/
def pack (size : Nat) (vs : Slots) : Bytes :=
  vs.flatMap fun v => v ++ List.replicate (stride size - size) 0

def unpack (size : Nat) : Nat → Bytes → Slots
  | 0, _ => []
  | n+1, bs => bs.take size :: unpack size n (bs.drop (stride size))

/-- Sparse finite representation, also used for overrides of array defaults. -/
abbrev Table (α : Type) := List (Bytes × α)

namespace Table
variable {α : Type}

def get : Table α → Bytes → Option α
  | [], _ => none
  | (k,v) :: rest, q => if k = q then some v else get rest q

def remove (xs : Table α) (k : Bytes) : Table α := xs.filter fun e => e.1 != k

def put (xs : Table α) (k : Bytes) (v : α) : Table α := (k,v) :: remove xs k

end Table

/-- Keys are byte strings, including any C object padding. Array indices
are little-endian u32. Sequences are stored oldest first. -/
structure State where
  spec : Spec
  cpus : Nat
  table : Table Slots := []
  items : List Bytes := []
  frozen : Bool := false
  deriving DecidableEq, Repr

def Spec.initial (s : Spec) (possibleCpus : Nat) : Result State := do
  s.check
  if possibleCpus == 0 then throw .outside
  return { spec := s, cpus := possibleCpus }

def Create.hasExtensions (c : Create) : Bool :=
  c.ifindex != 0 || c.mapExtra != 0 || c.vmlinuxValueId != 0 || c.valueTypeBtfObjFd != 0 ||
  c.mapTokenFd != 0 || c.exclProgHash != 0 || c.exclProgHashSize != 0

def Create.initial (c : Create) (possibleCpus : Nat) : Result State := do
  let some s := c.fields.spec | throw .outside
  if c.innerMapFd != 0 || c.hasExtensions then throw .outside
  s.initial possibleCpus

/-- The ordinary hash update decision, shared by keyed maps and hash-of-maps. -/
def hashCheck (present : Bool) (count capacity : Nat) (flags : UInt64) : Result Unit :=
  if flags > exist then .error .invalid
  else if present && flags == noExist then .error .exists
  else if !present && flags == exist then .error .noent
  else if !present && count >= capacity then .error .tooBig
  else .ok ()

namespace State

def width (m : State) : Nat := m.spec.valueSize.toNat
def capacity (m : State) : Nat := m.spec.maxEntries.toNat
def lanes (m : State) : Nat := if m.spec.perCpu then m.cpus else 1
def zeroSlots (m : State) : Slots := List.replicate m.lanes (List.replicate m.width 0)

def validKey (m : State) (k : Bytes) : Bool :=
  k.length == m.spec.keySize.toNat &&
    (m.spec.isHash || (m.spec.isArray && unsigned k < m.capacity))

/-- Partial function for hashes, total on the in-range keys for arrays. -/
def view (m : State) (k : Bytes) : Option Slots :=
  if !m.validKey k then none else
  match Table.get m.table k with
  | some vs => some vs
  | none => if m.spec.isArray then some m.zeroSlots else none

def checkPut (m : State) (k : Bytes) (vs : Slots) (flags : UInt64) : Result Unit :=
  if !(m.spec.isArray || m.spec.isHash) || k.length != m.spec.keySize.toNat ||
      vs.length != m.lanes || vs.any (fun v => v.length != m.width) then .error .outside
  else if flags > exist then .error .invalid
  else if !m.validKey k then .error .tooBig
  else if m.spec.isArray then
    if flags == noExist then .error .exists else .ok ()
  else hashCheck (Table.get m.table k).isSome m.table.length m.capacity flags

def put (m : State) (k : Bytes) (vs : Slots) (flags : UInt64) : Result State := do
  m.checkPut k vs flags
  return { m with table := Table.put m.table k vs }

def delete (m : State) (k : Bytes) : Result State :=
  if !m.spec.isHash then .error .invalid
  else if (m.view k).isNone then .error .noent
  else .ok { m with table := Table.remove m.table k }

/-- For hashes choose one enumeration of the keys. The kernel order is
unspecified. A null or absent current key restarts either enumeration. -/
def nextKey (m : State) (current : Option Bytes) : Result Bytes := do
  if m.spec.isArray then
    let n := (current.map unsigned).getD m.capacity
    if n >= m.capacity then return u32 0
    if n + 1 == m.capacity then throw .noent
    return little 4 (n+1)
  if !m.spec.isHash then throw .invalid
  let keys := m.table.map Prod.fst
  let i := (current.bind fun k => keys.idxOf? k).map (· + 1)
  let some next := keys[i.getD 0]? | throw .noent
  return next

def push (m : State) (v : Bytes) (flags : UInt64) : Result State :=
  if !m.spec.isSequence || v.length != m.width then .error .outside
  else if flags != anyFlag && flags != exist then .error .invalid
  else if m.items.length < m.capacity then .ok { m with items := m.items ++ [v] }
  else if flags == exist then .ok { m with items := m.items.drop 1 ++ [v] }
  else .error .tooBig

def peekPop (m : State) (pop : Bool) : Result (State × Bytes) := do
  if !m.spec.isSequence then throw .outside
  let fifo := m.spec.kind == .queue
  let some v := (if fifo then m.items.head? else m.items.getLast?) | throw .noent
  let rest := if fifo then m.items.drop 1 else m.items.dropLast
  return (if pop then { m with items := rest } else m, v)

end State
end Silmaril.Machine.BPF.Maps
