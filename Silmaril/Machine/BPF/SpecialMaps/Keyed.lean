module

public import Silmaril.Machine.BPF.SpecialMaps.Config

/-! Exact common LRU as a mathematical policy and longest-prefix matching on network bits. -/

@[expose] public section

namespace Silmaril.Machine.BPF.SpecialMaps

open Maps (Bytes Spec Slots Table)


namespace Lru

/-- Reuse the plain hash representation. The head is most recently used.
Per-CPU values still share one key order. -/
def empty (s : Spec) (cpus : Nat) : Maps.State :=
  let kind := if s.kind == .lruPercpuHash then .percpuHash else .hash
  { spec := { s with kind }, cpus }

/-- Helper hits promote. Syscall reads instead use State.readBuffer directly. -/
def touch (m : Maps.State) (k : Bytes) : Maps.State :=
  match m.view k with
  | none => m
  | some vs => { m with table := Table.put m.table k vs }

/-- Limit the MRU prefix after the flag check. Failed operations don't evict
in this ideal policy. Linux can reclaim nodes even before checking presence. -/
def insert (m : Maps.State) (k : Bytes) (vs : Slots) (flags : UInt64) :
    Maps.Result Maps.State := do
  if !m.spec.isHash || !m.validKey k || vs.length != m.lanes ||
      vs.any (fun v => v.length != m.width) then throw .outside
  Maps.hashCheck (m.view k).isSome 0 m.capacity flags
  return { m with table := (Table.put m.table k vs).take m.capacity }

def updateBuffer (m : Maps.State) (k v : Bytes) (flags : UInt64) : Maps.Result Maps.State :=
  if v.length != m.bufferSize then .error .outside
  else insert m k (if m.spec.perCpu then Maps.unpack m.width m.cpus v else [v]) flags

/-- Alternative userspace update at the node-allocation boundary. Supply
the actual reclaimed keys on a successful pop, or none for ENOMEM without
reclamation. A valid pop leaves space for the temporary node. Per-CPU EXIST
updates in place. Return the residual table even on a presence error. -/
def reclaimUpdate (m : Maps.State) (k v : Bytes) (flags : UInt64)
    (victims : Option (List Bytes)) : Maps.State × Option Error := Id.run do
  if !m.spec.isHash || !m.validKey k || v.length != m.bufferSize then
    return (m,some (.common .outside))
  if flags > 2 then return (m,some (.common .invalid))
  let inPlace := m.spec.perCpu && flags == 2
  let some keys := (if inPlace then some [] else victims) | return (m,some .noMem)
  let rest := { m with table := keys.foldl Table.remove m.table }
  if !inPlace && rest.table.length ≥ rest.capacity then return (m,some (.common .outside))
  match rest.updateBuffer k v flags with
  | .ok next => return (next,none)
  | .error e => return (rest,some (.common e))

def helper (m : Maps.State) (cpu : Nat) (h : Maps.Helper) :
    Maps.Result (Maps.State × Maps.HelperReply) := do
  if cpu >= m.cpus then throw .outside
  let i := if m.spec.perCpu then cpu else 0
  match h with
  | .lookup k => return (touch m k, .pointer (m.pointer k i))
  | .lookupCpu k n =>
    if !m.spec.perCpu then throw .outside
    return (if n.toNat < m.cpus then touch m k else m, .pointer (m.pointer k n.toNat))
  | .update k v f =>
    let vs := (m.view k).getD m.zeroSlots
    return (← insert m k (vs.set i v) f, .success)
  | .delete k => return (← m.delete k, .success)
  | _ => throw .outside

end Lru

/-- Least stored entry strictly after the current one in a total order.
Supply none to restart at the first entry. -/
def orderedNext {α : Type} (le : α → α → Bool) (xs : List α) (current : Option α) :
    Option α :=
  xs.foldl (fun best x =>
    if current.any (le x) || best.any (fun y => le y x) then best else some x) none

namespace Trie

abbrev Path := List Bool

/-- Native u32 length followed by MSB-first data. Insignificant bits do
not participate in prefix identity. -/
def decode (s : Spec) (k : Bytes) : Option Path :=
  let n := (Maps.read32 k 0).toNat
  if k.length != s.keySize.toNat || n > 8 * (k.length - 4) then none
  else some (((k.drop 4).flatMap fun b =>
    (List.range 8).map fun i => b.toNat.testBit (7 - i)).take n)

structure Entry where
  path : Path
  key : Bytes
  value : Bytes
  deriving DecidableEq, Repr

def matchesKey (q : Path) (e : Entry) : Bool :=
  q.take e.path.length == e.path

def longest : List Entry → Option Entry
  | [] => none
  | e :: es =>
    match longest es with
    | none => some e
    | some b => if e.path.length ≥ b.path.length then some e else some b

def find (xs : List Entry) (q : Path) : Option Entry :=
  longest (xs.filter (matchesKey q))

def lookup (s : Spec) (xs : List Entry) (k : Bytes) : Option Bytes := do
  let q ← decode s k
  return (← find xs q).value

def update (s : Spec) (xs : List Entry) (k v : Bytes) (flags : UInt64) :
    Result (List Entry) := do
  if v.length != s.valueSize.toNat then throw (.common .outside)
  let some p := decode s k | throw (.common .invalid)
  let present := xs.any (·.path == p)
  fromMaps (Maps.hashCheck present 0 s.maxEntries.toNat flags)
  if !present && xs.length ≥ s.maxEntries.toNat then throw .noSpace
  return ⟨p,k,v⟩ :: xs.filter (·.path != p)

def delete (s : Spec) (xs : List Entry) (k : Bytes) : Result (List Entry) := do
  let some p := decode s k | throw (.common .invalid)
  if !xs.any (·.path == p) then throw (.common .noent)
  return xs.filter (·.path != p)

/-- Left subtree, right subtree, then the parent. Retain the original
trailing data bytes for GET_NEXT_KEY. -/
def before : Path → Path → Bool
  | _, [] => true
  | [], _ :: _ => false
  | a :: as, b :: bs => if a == b then before as bs else !a

def next (s : Spec) (xs : List Entry) (current : Option Bytes) : Option Bytes :=
  let entry := (current.bind (decode s)).bind fun p => xs.find? (·.path == p)
  (orderedNext (fun a b => before a.path b.path) xs entry).map Entry.key

end Trie

end Silmaril.Machine.BPF.SpecialMaps
