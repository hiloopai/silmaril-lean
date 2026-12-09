module

public import Silmaril.Machine.BPF.SpecialMaps.Defs
import Silmaril.Proofs.Machine.BPF.SpecialMaps.Model
import Silmaril.Proofs.Machine.BPF.SpecialMaps.Ring

public section

namespace Silmaril.Machine.BPF.SpecialMaps
open Maps (Bytes Table Spec)

theorem arena_release (a : Arena) (i n j : Nat) :
    j ∈ (a.release i n).live ↔ j ∈ a.live ∧ (j < i ∨ i + n ≤ j) :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.arena_release a i n j

theorem bloom_insert (b : Bloom.Filter) (v : Bytes) :
    Bloom.contains (Bloom.insert b v) v = true :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.bloom_insert b v

theorem bloom_monotone (b : Bloom.Filter) (v q : Bytes) (h : Bloom.contains b q = true) :
    Bloom.contains (Bloom.insert b v) q = true :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.bloom_monotone b v q h

theorem bloom_push_peek (s : Spec) (b b' : Bloom.Filter) (v : Bytes) (flags : UInt64)
    (h : Bloom.push s b v flags = .ok b') : Bloom.peek s b' v = .ok () :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.bloom_push_peek s b b' v flags h

theorem family_none (t : Maps.MapType) :
    family t = none ↔ t ∈ [.unspec, .hash, .array, .percpuHash, .percpuArray,
      .queue, .stack, .arrayOfMaps, .hashOfMaps] :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.family_none t

theorem lru_inplace (m : Maps.State) (k v : Bytes) (victims : Option (List Bytes))
    (pc : m.spec.perCpu) :
    Lru.reclaimUpdate m k v 2 victims = Lru.reclaimUpdate m k v 2 (some []) :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.lru_inplace m k v victims pc

theorem lru_insert (m m' : Maps.State) (k : Bytes) (vs : Maps.Slots) (f : UInt64)
    (hc : m.capacity > 0) (h : Lru.insert m k vs f = .ok m') :
    m'.table.length ≤ m.capacity ∧ m'.table.head? = some (k,vs) :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.lru_insert m m' k vs f hc h

theorem lru_touch (m : Maps.State) (k q : Bytes) :
    (Lru.touch m k).view q = m.view q :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.lru_touch m k q

theorem program_put (xs : Table Refs.Target) (slot id : UInt32) :
    Refs.program (Table.put xs (Maps.u32 slot) (.object id.toUInt64)) slot = some id :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.program_put xs slot id

theorem storage_preserves (s : Spec) (xs : Table Bytes) (owner : UInt64)
    (v : Bytes) (init : Option Bytes) (h : Table.get xs (Maps.u64 owner) = some v) :
    Storage.get s xs owner init 1 = (xs, some v) :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.storage_preserves s xs owner v init h

theorem syscall_padded (m : State) (env : Objects) (fd : UInt32) (read : Maps.Read)
    (a : Maps.Attr) (n : Nat) (h : a.extent + n ≤ 168) :
    m.syscallBytes env fd read a.cmd (a.encode ++ List.replicate n 0) =
      m.syscall env fd read a :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.syscall_padded m env fd read a n h

theorem trace_width (s : Spec) (xs : Table Trace.Bucket) (k : Bytes) (b : Trace.Bucket)
    (h : Table.get xs k = some b) (fits : b.data.length ≤ s.valueSize.toNat) :
    (Trace.extract s xs k).map List.length = some s.valueSize.toNat :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.trace_width s xs k b h fits

theorem trace_present (s : Spec) (xs ys : Table Trace.Bucket) (kernel user : List UInt64)
    (resolve : Trace.Resolve) (flags : UInt64) (id : UInt32)
    (h : Trace.getId s xs kernel user resolve flags = .ok (ys,id)) :
    (Trace.extract s ys (Maps.u32 id)).isSome :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.trace_present s xs ys kernel user resolve flags id h

theorem trie_miss (xs : List Trie.Entry) (q : Trie.Path) :
    Trie.find xs q = none ↔ ∀ e ∈ xs, Trie.matchesKey q e = false :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.trie_miss xs q

theorem trie_best (xs : List Trie.Entry) (q : Trie.Path) (e : Trie.Entry)
    (h : Trie.find xs q = some e) :
    e ∈ xs ∧ q.take e.path.length = e.path ∧
      ∀ b ∈ xs, q.take b.path.length = b.path → b.path.length ≤ e.path.length :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.trie_best xs q e h

open Ring

theorem ring_empty (side : Producer) (n : Nat) :
    ({ side, capacity := n } : Buffer).Valid :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.ring_empty side n

theorem ring_reserve (b b' : Buffer) (n t : Nat) (hb : b.Valid)
    (h : reserve b n = .ok (b',t)) :
    b'.Valid ∧ t = b.producer ∧ b'.used = b.used + extent n ∧ t < b'.producer :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.ring_reserve b b' n t hb h

theorem ring_commit (b b' : Buffer) (t : Nat) (v : Option Bytes) (f : UInt64)
    (w : Bool) (hb : b.Valid) (h : commit b t v f = .ok (b',w)) :
    b'.Valid ∧ b'.consumer = b.consumer ∧ b'.producer = b.producer ∧
      ∀ r ∈ b'.records, r.ticket = t → r.phase ≠ .busy :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.ring_commit b b' t v f w hb h

theorem ring_busy (b : Buffer) (r : Record) (rs : List Record)
    (h : b.records = r :: rs) (busy : r.phase = .busy) : consume b = none :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.ring_busy b r rs h busy

theorem ring_consume (b b' : Buffer) (v : Option Bytes) (hb : b.Valid)
    (h : consume b = some (b',v)) :
    b'.Valid ∧ b'.used < b.used ∧ b'.producer = b.producer :=
  Silmaril.Proofs.Machine.BPF.SpecialMaps.ring_consume b b' v hb h

end Silmaril.Machine.BPF.SpecialMaps
