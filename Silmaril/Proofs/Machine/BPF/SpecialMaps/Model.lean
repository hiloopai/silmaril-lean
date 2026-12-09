module

public import Silmaril.Machine.BPF.SpecialMaps.Defs
import Silmaril.Machine.BPF.Maps.Thms

public section

namespace Silmaril.Proofs.Machine.BPF.SpecialMaps
open Silmaril.Machine.BPF Silmaril.Machine.BPF.SpecialMaps
open Silmaril.Machine.BPF.Maps (Bytes Table Spec)

theorem syscall_padded (m : State) (env : Objects) (fd : UInt32) (read : Maps.Read)
    (a : Maps.Attr) (n : Nat) (h : a.extent + n ≤ 168) :
    m.syscallBytes env fd read a.cmd (a.encode ++ List.replicate n 0) =
      m.syscall env fd read a := by
  simp [State.syscallBytes, Maps.attr_padded_roundtrip a n h]

theorem lru_inplace (m : Maps.State) (k v : Bytes) (victims : Option (List Bytes))
    (pc : m.spec.perCpu) :
    Lru.reclaimUpdate m k v 2 victims = Lru.reclaimUpdate m k v 2 (some []) := by
  simp [Lru.reclaimUpdate, pc]

theorem family_none (t : Maps.MapType) :
    family t = none ↔ t ∈ [.unspec, .hash, .array, .percpuHash, .percpuArray,
      .queue, .stack, .arrayOfMaps, .hashOfMaps] := by
  cases t <;> decide

theorem lru_insert (m m' : Maps.State) (k : Bytes) (vs : Maps.Slots) (f : UInt64)
    (hc : m.capacity > 0) (h : Lru.insert m k vs f = .ok m') :
    m'.table.length ≤ m.capacity ∧ m'.table.head? = some (k,vs) := by
  unfold Lru.insert at h
  split at h
  · contradiction
  · cases hx : Maps.hashCheck (m.view k).isSome 0 m.capacity f <;>
      simp [hx, bind, Except.bind, pure, Except.pure] at h
    subst m'
    cases he : m.capacity with
    | zero => omega
    | succ n => simp [Table.put, Nat.min_le_left]

private theorem longest_none (xs : List Trie.Entry) : Trie.longest xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [Trie.longest]
  | cons x xs =>
    simp only [Trie.longest]
    cases Trie.longest xs <;> simp
    split <;> simp

private theorem longest_spec (xs : List Trie.Entry) (e : Trie.Entry)
    (h : Trie.longest xs = some e) :
    e ∈ xs ∧ ∀ b ∈ xs, b.path.length ≤ e.path.length := by
  induction xs generalizing e with
  | nil => simp [Trie.longest] at h
  | cons x xs ih =>
    cases ht : Trie.longest xs with
    | none =>
      have := (longest_none xs).mp ht
      subst xs
      simp [Trie.longest] at h
      subst e
      simp
    | some y =>
      have hy := ih y ht
      simp only [Trie.longest, ht] at h
      split at h <;> grind

theorem trie_miss (xs : List Trie.Entry) (q : Trie.Path) :
    Trie.find xs q = none ↔ ∀ e ∈ xs, Trie.matchesKey q e = false := by
  simp [Trie.find, longest_none]

theorem trie_best (xs : List Trie.Entry) (q : Trie.Path) (e : Trie.Entry)
    (h : Trie.find xs q = some e) :
    e ∈ xs ∧ q.take e.path.length = e.path ∧
      ∀ b ∈ xs, q.take b.path.length = b.path → b.path.length ≤ e.path.length := by
  have hs := longest_spec (xs.filter (Trie.matchesKey q)) e h
  simpa [Trie.matchesKey, and_assoc] using hs

theorem bloom_insert (b : Bloom.Filter) (v : Bytes) :
    Bloom.contains (Bloom.insert b v) v = true := by
  change ((Bloom.positions b v).all fun i =>
    (Bloom.positions b v ++ b.marked).contains i) = true
  simp
  grind

theorem bloom_monotone (b : Bloom.Filter) (v q : Bytes) (h : Bloom.contains b q = true) :
    Bloom.contains (Bloom.insert b v) q = true := by
  change ((Bloom.positions b q).all fun i =>
    (Bloom.positions b v ++ b.marked).contains i) = true
  simp [Bloom.contains] at h ⊢
  grind

theorem trace_width (s : Spec) (xs : Table Trace.Bucket) (k : Bytes) (b : Trace.Bucket)
    (h : Table.get xs k = some b) (fits : b.data.length ≤ s.valueSize.toNat) :
    (Trace.extract s xs k).map List.length = some s.valueSize.toNat := by
  simp [Trace.extract, h, fits]

theorem storage_preserves (s : Spec) (xs : Table Bytes) (owner : UInt64)
    (v : Bytes) (init : Option Bytes) (h : Table.get xs (Maps.u64 owner) = some v) :
    Storage.get s xs owner init 1 = (xs, some v) := by
  simp [Storage.get, h]

theorem program_put (xs : Table Refs.Target) (slot id : UInt32) :
    Refs.program (Table.put xs (Maps.u32 slot) (.object id.toUInt64)) slot = some id := by
  simp [Refs.program, Table.put, Table.get]

theorem arena_release (a : Arena) (i n j : Nat) :
    j ∈ (a.release i n).live ↔ j ∈ a.live ∧ (j < i ∨ i + n ≤ j) := by
  simp [Arena.release]

theorem bloom_push_peek (s : Spec) (b b' : Bloom.Filter) (v : Bytes) (flags : UInt64)
    (h : Bloom.push s b v flags = .ok b') : Bloom.peek s b' v = .ok () := by
  simp only [Bloom.push] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h
      simp_all [Bloom.peek, bloom_insert]

private theorem record_present (s : Spec) (xs ys : Table Trace.Bucket) (hash : UInt32)
    (data : Bytes) (flags : UInt64) (id : UInt32)
    (h : Trace.record s xs hash data flags = .ok (ys,id)) :
    (Trace.extract s ys (Maps.u32 id)).isSome := by
  simp only [Trace.record] at h
  cases hx : Table.get xs (Maps.u32 (Trace.bucketId s hash)) with
  | none =>
    simp [hx] at h
    grind [Trace.extract, Table.put, Table.get]
  | some old =>
    simp [hx] at h
    grind [Trace.extract, Table.put, Table.get]

theorem trace_present (s : Spec) (xs ys : Table Trace.Bucket) (kernel user : List UInt64)
    (resolve : Trace.Resolve) (flags : UInt64) (id : UInt32)
    (h : Trace.getId s xs kernel user resolve flags = .ok (ys,id)) :
    (Trace.extract s ys (Maps.u32 id)).isSome := by
  simp only [Trace.getId] at h
  repeat' first | contradiction | exact record_present _ _ _ _ _ _ _ h | split at h

private theorem get_other {α : Type} (xs : Table α) (k q : Bytes) (h : k ≠ q) :
    Table.get (Table.remove xs k) q = Table.get xs q := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨x,v⟩
    unfold Table.remove at *
    by_cases hx : x = k <;> simp [hx, h, Table.get, ih]

theorem lru_touch (m : Maps.State) (k q : Bytes) :
    (Lru.touch m k).view q = m.view q := by
  unfold Lru.touch
  cases hv : m.view k with
  | none => rfl
  | some v =>
    let m' := { m with table := Table.put m.table k v }
    change m'.view q = m.view q
    have hkey : m'.validKey q = m.validKey q := rfl
    by_cases h : k = q
    · subst q
      have key : m.validKey k := by
        cases hk : m.validKey k <;> simp [Maps.State.view, hk] at *
      rw [hv]
      unfold Maps.State.view
      rw [hkey, key]
      simp [m', Table.put, Table.get]
    · have same : Table.get m'.table q = Table.get m.table q := by
        simp [m', Table.put, Table.get, h, get_other _ _ _ h]
      unfold Maps.State.view
      rw [hkey, same]
      rfl

end Silmaril.Proofs.Machine.BPF.SpecialMaps
