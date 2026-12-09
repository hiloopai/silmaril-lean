module

public import Silmaril.Machine.BPF.SpecialMaps.Hash
public import Silmaril.Machine.BPF.SpecialMaps.Keyed
public import Silmaril.Machine.BPF.SpecialMaps.References
public import Silmaril.Machine.BPF.SpecialMaps.Ring
public import Silmaril.Machine.BPF.SpecialMaps.Storage

/-! One resolved map FD, successful output copies, plain values. Construct states through initial. -/

@[expose] public section

namespace Silmaril.Machine.BPF.SpecialMaps

open Maps (Bytes Spec Table Attr Create Read)


inductive Body where
  | lru (state : Maps.State)
  | trie (entries : List Trie.Entry)
  | bloom (filter : Bloom.Filter)
  | ring (buffer : Ring.Buffer)
  | trace (buckets : Table Trace.Bucket)
  | refs (targets : Table Refs.Target)
  | localStore (owners : Table Bytes)
  | attached (buffers : Table Bytes)
  | ops (phase : Ops)
  | arena (region : Arena)
  deriving DecidableEq, Repr

structure State where
  spec : Spec
  cpus : Nat
  body : Body
  frozen : Bool := false
  deriving DecidableEq, Repr

def initial (c : Create) (possibleCpus : Nat) (seed : UInt32) : Result State := do
  let (s, f) ← checkCreate c
  if possibleCpus == 0 then throw (.common .outside)
  let body : Body := match f with
    | .lru => .lru (Lru.empty s possibleCpus)
    | .trie => .trie []
    | .bloom => .bloom (Bloom.empty s c.mapExtra seed)
    | .ring => .ring { side := if s.kind == .ringbuf then .bpf else .user,
                       capacity := s.maxEntries.toNat }
    | .trace => .trace []
    | .refs => .refs []
    | .localStore => .localStore []
    | .attached => .attached []
    | .ops => .ops .init
    | .arena => .arena { base := c.mapExtra, pages := s.maxEntries.toNat }
  return { spec := s, cpus := possibleCpus, body }

/-- Slot-to-program-ID observation for consumers that model transfer separately. -/
def State.program (m : State) (slot : UInt32) : Option UInt32 :=
  match m.body with
  | .refs xs => if m.spec.kind == .progArray then Refs.program xs slot else none
  | _ => none

def State.bufferSize (m : State) : Nat :=
  match m.body with
  | .lru h => h.bufferSize
  | .attached _ => Storage.width m.spec m.cpus
  | _ => m.spec.valueSize.toNat

def found {α : Type} : Option α → Result α
  | none => .error (.common .noent)
  | some x => .ok x

/-- Element subroutines expect sized keys and values. Bloom lookup consumes
the value argument and performs no copy out. See syscall for that case. -/
def State.readElem (m : State) (env : Objects) (k : Bytes) (remove : Bool) :
    Result (Body × Bytes) := do
  let s := m.spec
  match m.body with
  | .lru h =>
    let (h',v) ← fromMaps (h.readBuffer k remove)
    return (.lru h',v)
  | .trace xs =>
    let v ← found (Trace.extract s xs k)
    return (if remove then .trace (Table.remove xs k) else m.body, v)
  | b =>
    if remove then throw (.common .notSupp)
    let v ← match b with
      | .trie xs => found (Trie.lookup s xs k)
      | .refs xs => Refs.lookup s xs k
      | .localStore xs => do
        let owner ← env.resolve s.kind (Maps.read32 k 0)
        found (Table.get xs (Maps.u64 owner))
      | .attached xs => found (Table.get xs (Storage.attachment k))
      | .ring _ => throw (.common .notSupp)
      | .arena _ => throw (.common .invalid)
      | _ => throw (.common .outside)
    return (b,v)

def State.putElem (m : State) (env : Objects) (k v : Bytes) (flags : UInt64) :
    Result Body := do
  let s := m.spec
  match m.body with
  | .lru h => return .lru (← fromMaps (Lru.updateBuffer h k v flags))
  | .trie xs => return .trie (← Trie.update s xs k v flags)
  | .bloom b => return .bloom (← Bloom.push s b v flags)
  | .trace _ => throw (.common .invalid)
  | .refs xs => return .refs (← Refs.update s m.cpus env xs k v flags)
  | .localStore xs =>
    let owner ← env.resolve s.kind (Maps.read32 k 0)
    return .localStore (← Storage.update xs owner v flags)
  | .attached xs => return .attached (← Storage.replace xs k v flags)
  | .ops o => return .ops (← o.install (s.flags == 8192) (Maps.read32 k 0) v flags)
  | .ring _ => throw (.common .notSupp)
  | .arena _ => throw .opNotSupp

def State.delElem (m : State) (env : Objects) (k : Bytes) : Result Body := do
  let s := m.spec
  match m.body with
  | .lru h => return .lru (← fromMaps (h.delete k))
  | .trie xs => return .trie (← Trie.delete s xs k)
  | .trace xs =>
    if Maps.unsigned k ≥ pow2Ceil s.maxEntries.toNat then throw (.common .tooBig)
    if (Table.get xs k).isNone then throw (.common .noent)
    return .trace (Table.remove xs k)
  | .refs xs => return .refs (← Refs.delete s xs k)
  | .localStore xs =>
    let owner ← env.resolve s.kind (Maps.read32 k 0)
    return .localStore (← Storage.delete xs owner)
  | .attached _ => throw (.common .invalid)
  | .ops o => return .ops (← o.unregister (s.flags == 8192))
  | .ring _ => throw (.common .notSupp)
  | .arena _ | .bloom _ => throw .opNotSupp

def nextIn (keys : List Bytes) (current : Option Bytes) : Result Bytes :=
  let i := (current.bind keys.idxOf?).map (· + 1)
  found keys[i.getD 0]?

def State.nextKey (m : State) (current : Option Bytes) : Result Bytes :=
  let indices : Maps.State := { spec := { m.spec with kind := .array }, cpus := m.cpus }
  match m.body with
  | .lru h => fromMaps (h.nextKey current)
  | .trie xs => found (Trie.next m.spec xs current)
  | .trace xs =>
    let keys := xs.map Prod.fst
    found (orderedNext (fun a b => Maps.unsigned a ≤ Maps.unsigned b)
      keys (current.filter keys.contains))
  | .refs xs =>
    if Refs.hashed m.spec.kind then nextIn (xs.map Prod.fst) current
    else fromMaps (indices.nextKey current)
  | .ops _ => fromMaps (indices.nextKey current)
  | .ring _ | .localStore _ => .error (.common .notSupp)
  | .arena _ | .bloom _ => .error .opNotSupp
  | .attached _ => .error (.common .outside)

structure Reply where
  state : State
  write : Option (UInt64 × Bytes) := none
  deriving DecidableEq, Repr

/-- One read/write FD with already validated metadata. Freeze only guards
userspace writes. Caller supplies readable inputs and eligible objects. -/
def State.syscall (m : State) (env : Objects) (fd : UInt32) (read : Read) (a : Attr) :
    Result Reply := do
  let check := fun (target : UInt32) (writing : Bool) =>
    if fd != target then .error (.common .badFd)
    else if writing && m.frozen then .error (.common .perm)
    else (.ok () : Result Unit)
  let key := fun addr => fromMaps (Maps.copyIn read addr m.spec.keySize.toNat)
  let value := fun addr => fromMaps (Maps.copyIn read addr m.bufferSize)
  match a with
  | .lookup e | .lookupDelete e =>
    let remove := a.cmd == 21
    check e.fd remove
    if e.flags != 0 then throw (.common .invalid)
    let k ← key e.key
    if let .bloom b := m.body then
      if remove then throw (.common .notSupp)
      Bloom.peek m.spec b (← value e.value)
      return { state := m }
    let (body,v) ← m.readElem env k remove
    return ⟨{ m with body }, some (e.value,v)⟩
  | .update e =>
    check e.fd true
    let k ← key e.key
    let v ← if m.bufferSize == 0 then pure [] else value e.value
    let body ← m.putElem env k v e.flags
    return { state := { m with body } }
  | .delete target addr =>
    check target true
    let body ← m.delElem env (← key addr)
    return { state := { m with body } }
  | .nextKey target addr out =>
    check target false
    let current ← if addr == 0 then pure none else some <$> key addr
    return ⟨m, some (out, ← m.nextKey current)⟩
  | .freeze target =>
    check target true
    if m.spec.kind == .structOps then throw (.common .notSupp)
    return { state := { m with frozen := true } }
  | _ => throw (.common .outside)

def State.syscallBytes (m : State) (env : Objects) (fd : UInt32) (read : Read)
    (cmd : UInt32) (bs : Bytes) : Result Reply :=
  match Attr.decode cmd bs with
  | some a => m.syscall env fd read a
  | none => .error (.common .outside)

end Silmaril.Machine.BPF.SpecialMaps
