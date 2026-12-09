module

public import Silmaril.Machine.BPF.Syscall.Defs
import Silmaril.Proofs.Machine.BPF.Syscall.Objects
import Silmaril.Proofs.Machine.BPF.Syscall.Effects
import Silmaril.Proofs.Machine.BPF.Syscall.Batch

public section
namespace Silmaril.Machine.BPF.Syscall
open Maps (Attr State Elem Bytes Batch)

/-- Canonical layouts through the full union preserve the entire response. -/
theorem abi_call (cfg : Platform) (s : Store) (mem : Memory) (a : Attr) (n : Nat)
    (h : a.extent + n ≤ 168) :
    invokeBytes cfg s mem a.cmd (a.encode ++ List.replicate n 0) =
      some (wire (invoke cfg s mem a) n) :=
  Silmaril.Proofs.Machine.BPF.Syscall.abi_call cfg s mem a n h

theorem write_read (mem out : Memory) (a : UInt64) (v : Bytes)
    (h : mem.write a v = some out) : out.read a v.length = some v :=
  Silmaril.Proofs.Machine.BPF.Syscall.write_read mem out a v h

theorem nextId_least (s : Store) (start id : UInt32) (h : s.nextId true start = .ok id) :
    start < id ∧ id ∈ s.maps.map Prod.fst ∧
      ∀ j ∈ s.maps.map Prod.fst, start < j → id ≤ j :=
  Silmaril.Proofs.Machine.BPF.Syscall.nextId_least s start id h

theorem resolve_save (s : Store) (fd id : UInt32) (ref : Fd) (m old : State)
    (h : s.resolve fd = some (ref, old)) :
    (s.save id m).resolve fd = some (ref, if ref.id = id then m else old) :=
  Silmaril.Proofs.Machine.BPF.Syscall.resolve_save s fd id ref m old h

theorem dup_resolves (s t : Store) (fd copy : UInt32) (ref : Fd) (m : State)
    (h : s.resolve fd = some (ref, m)) (dup : s.dup fd = .ok (t, copy)) :
    t.resolve copy = some (ref, m) ∧ t.resolve fd = some (ref, m) :=
  Silmaril.Proofs.Machine.BPF.Syscall.dup_resolves s t fd copy ref m h dup

theorem open_resolves (s t : Store) (id flags fd : UInt32) (m : State)
    (hm : s.maps.lookup id = some m) (ho : s.openId true id flags = .ok (t, fd)) :
    ∃ access, Access.ofFlags flags = some access ∧ t.resolve fd = some (⟨id, access⟩, m) :=
  Silmaril.Proofs.Machine.BPF.Syscall.open_resolves s t id flags fd m hm ho

theorem close_lifetime (s t : Store) (fd : UInt32) (ref : Fd)
    (hf : s.fds.lookup fd = some ref) (hc : s.close fd = .ok t) :
    fd ∉ t.fds.map Prod.fst ∧
      (if t.fds.any (·.2.id == ref.id) then t.maps = s.maps
       else ref.id ∉ t.maps.map Prod.fst) :=
  Silmaril.Proofs.Machine.BPF.Syscall.close_lifetime s t fd ref hf hc

theorem update_alias (cfg : Platform) (s : Store) (mem : Memory) (e : Elem)
    (alias : UInt32) (ref other : Fd) (m t : State) (k v : Bytes)
    (hfd : s.resolve e.fd = some (ref, m)) (ha : s.resolve alias = some (other, m))
    (hid : other.id = ref.id) (hw : ref.access ≠ .ro) (hf : m.frozen = false)
    (hk : Maps.copyIn mem.read e.key m.spec.keySize.toNat = .ok k)
    (hv : Maps.copyIn mem.read e.value m.bufferSize = .ok v)
    (hu : m.updateBuffer k v e.flags = .ok t) :
    let r := invoke cfg s mem (.update e)
    r.rc = some 0 ∧ r.store.resolve alias = some (other, t) ∧ r.mem = mem :=
  Silmaril.Proofs.Machine.BPF.Syscall.update_alias cfg s mem e alias ref other m t k v hfd ha hid hw hf hk hv hu

theorem lookup_copy (cfg : Platform) (s : Store) (mem out : Memory) (e : Elem)
    (ref : Fd) (m : State) (k v : Bytes)
    (hfd : s.resolve e.fd = some (ref, m)) (hr : ref.access ≠ .wo) (hf : e.flags = 0)
    (hk : Maps.copyIn mem.read e.key m.spec.keySize.toNat = .ok k)
    (hv : m.readBuffer k false = .ok (m, v)) (ho : mem.write e.value v = some out) :
    let r := invoke cfg s mem (.lookup e)
    r.rc = some 0 ∧ r.mem = out ∧ r.store.resolve e.fd = some (ref, m) :=
  Silmaril.Proofs.Machine.BPF.Syscall.lookup_copy cfg s mem out e ref m k v hfd hr hf hk hv ho

/-- A successful single-lane put is visible through any readable FD for the same ID. -/
theorem update_lookup (cfg : Platform) (s : Store) (mem out : Memory) (e : Elem)
    (alias : UInt32) (dest : UInt64) (ref other : Fd) (m t : State) (k v : Bytes)
    (hfd : s.resolve e.fd = some (ref, m)) (ha : s.resolve alias = some (other, m))
    (hid : other.id = ref.id) (hw : ref.access ≠ .ro) (hr : other.access ≠ .wo)
    (hf : m.frozen = false) (hs : m.spec.isSequence = false) (hc : m.spec.perCpu = false)
    (hk : Maps.copyIn mem.read e.key m.spec.keySize.toNat = .ok k)
    (hv : Maps.copyIn mem.read e.value m.bufferSize = .ok v)
    (hlen : v.length = m.bufferSize) (hp : m.put k [v] e.flags = .ok t)
    (ho : mem.write dest v = some out) :
    let u := invoke cfg s mem (.update e)
    let l := invoke cfg u.store u.mem (.lookup ⟨alias, e.key, dest, 0⟩)
    u.rc = some 0 ∧ l.rc = some 0 ∧ l.mem.read dest v.length = some v :=
  Silmaril.Proofs.Machine.BPF.Syscall.update_lookup cfg s mem out e alias dest ref other m t k v
    hfd ha hid hw hr hf hs hc hk hv hlen hp ho

theorem freeze_alias (cfg : Platform) (s : Store) (mem : Memory) (fd alias : UInt32)
    (ref other : Fd) (m : State) (hfd : s.resolve fd = some (ref, m))
    (ha : s.resolve alias = some (other, m)) (hid : other.id = ref.id)
    (hw : ref.access ≠ .ro) (hf : m.frozen = false) :
    let r := invoke cfg s mem (.freeze fd)
    r.rc = some 0 ∧ r.store.resolve alias = some (other, { m with frozen := true }) :=
  Silmaril.Proofs.Machine.BPF.Syscall.freeze_alias cfg s mem fd alias ref other m hfd ha hid hw hf

theorem percpu_row (m : State) (mem : Memory) (b : Batch) (i : Nat) (k : Bytes)
    (vs : Maps.Slots) (cpu : m.spec.perCpu) (count : vs.length = m.cpus)
    (sizes : ∀ v ∈ vs, v.length = m.width)
    (hk : Maps.copyIn mem.read (atIndex b.keys i m.spec.keySize.toNat) m.spec.keySize.toNat = .ok k)
    (hv : Maps.copyIn mem.read (atIndex b.values i m.bufferSize) m.bufferSize =
      .ok (Maps.pack m.width vs)) :
    mutateOne m mem b false i = m.put k vs b.elemFlags :=
  Silmaril.Proofs.Machine.BPF.Syscall.percpu_row m mem b i k vs cpu count sizes hk hv

theorem update_batch (cfg : Platform) (s : Store) (mem : Memory) (b : Batch)
    (ref : Fd) (m : State) (hd : s.resolve b.fd = some (ref, m))
    (hw : permitted ref m false true) (ht : m.spec.isHash || m.spec.isArray)
    (hf : b.elemFlags = 0) (hn : b.count ≠ 0) :
    let p := mutate mem b false b.count.toNat 0 m
    invoke cfg s mem (.batch .update b) =
      ⟨s.save ref.id p.map, p.mem, .batch .update { b with count := p.count.toUInt32 }, p.rc⟩ :=
  Silmaril.Proofs.Machine.BPF.Syscall.update_batch cfg s mem b ref m hd hw ht hf hn

/-- Exactly the reported prefix committed. A short result identifies the failing row. -/
theorem mutate_prefix (mem : Memory) (b : Batch) (del : Bool) (n i : Nat) (m : State) :
    let p := mutate mem b del n i m
    i ≤ p.count ∧ p.count ≤ i+n ∧
    (List.range' i (p.count - i)).foldlM (fun t j => mutateOne t mem b del j) m = .ok p.map ∧
    (if p.count = i+n then p.rc = some 0
     else ∃ e, mutateOne p.map mem b del p.count = .error e ∧ p.rc = e.status) :=
  Silmaril.Proofs.Machine.BPF.Syscall.mutate_prefix mem b del n i m

theorem batch_bound (m : State) (mem : Memory) (op : Maps.BatchOp)
    (b : Batch) (hash : Bytes → Nat) :
    (batch m mem op b hash).count ≤ b.count.toNat :=
  Silmaril.Proofs.Machine.BPF.Syscall.batch_bound m mem op b hash

/-- An oversized bucket remains intact for retry at the returned cursor. -/
theorem bucket_retry (b : Batch) (hash : Bytes → Nat) (del : Bool) (n i : Nat)
    (p : Progress) (out : Memory) (ha : p.map.spec.isArray = false)
    (full : (bucketKeys p.map hash i).length > b.count.toNat - p.count)
    (ho : p.mem.write b.outBatch (Maps.little 4 i) = some out) :
    hashLookup b hash del (n+1) i p =
      ⟨p.map, out, p.count, if p.count == 0 then some (-28) else some 0⟩ :=
  Silmaril.Proofs.Machine.BPF.Syscall.bucket_retry b hash del n i p out ha full ho

theorem bucket_removal (ks : List Bytes) (m t : State) (vs : Bytes)
    (hh : m.spec.isHash) (h : takeBucket true ks m = .ok (t, vs)) :
    t.view = fun q => if q ∈ ks then none else m.view q :=
  Silmaril.Proofs.Machine.BPF.Syscall.bucket_removal ks m t vs hh h

end Silmaril.Machine.BPF.Syscall
