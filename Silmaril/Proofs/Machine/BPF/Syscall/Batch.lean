module

public import Silmaril.Machine.BPF.Syscall.Defs
import Silmaril.Machine.BPF.Maps.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.Syscall
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Syscall
open Maps (State Batch Bytes)

theorem mutate_prefix (mem : Memory) (b : Batch) (del : Bool) (n i : Nat) (m : State) :
    let p := mutate mem b del n i m
    i ≤ p.count ∧ p.count ≤ i+n ∧
    (List.range' i (p.count - i)).foldlM (fun t j => mutateOne t mem b del j) m = .ok p.map ∧
    (if p.count = i+n then p.rc = some 0
     else ∃ e, mutateOne p.map mem b del p.count = .error e ∧ p.rc = e.status) := by
  induction n generalizing i m with
  | zero => simp [mutate, pure, Except.pure]
  | succ n ih =>
    cases h : mutateOne m mem b del i with
    | error e =>
      simp [mutate, h, pure, Except.pure]
    | ok t =>
      let p := mutate mem b del n (i+1) t
      obtain ⟨lo, hi, done, stop⟩ := ih (i+1) t
      have len : p.count - i = p.count - (i+1) + 1 := by unfold p; omega
      have last : i + (n+1) = i+1+n := by omega
      simp only [mutate, h, last]
      refine ⟨by omega, hi, ?_, stop⟩
      rw [len, List.range'_succ, List.foldlM_cons, h]
      exact done

theorem percpu_row (m : State) (mem : Memory) (b : Batch) (i : Nat) (k : Bytes)
    (vs : Maps.Slots) (cpu : m.spec.perCpu) (count : vs.length = m.cpus)
    (sizes : ∀ v ∈ vs, v.length = m.width)
    (hk : Maps.copyIn mem.read (atIndex b.keys i m.spec.keySize.toNat) m.spec.keySize.toNat = .ok k)
    (hv : Maps.copyIn mem.read (atIndex b.values i m.bufferSize) m.bufferSize =
      .ok (Maps.pack m.width vs)) :
    mutateOne m mem b false i = m.put k vs b.elemFlags := by
  simp [mutateOne, hk, hv, bind, Except.bind, Maps.percpu_update m k vs _ cpu count sizes]

theorem update_batch (cfg : Platform) (s : Store) (mem : Memory) (b : Batch)
    (ref : Fd) (m : State) (hd : s.resolve b.fd = some (ref, m))
    (hw : permitted ref m false true) (ht : m.spec.isHash || m.spec.isArray)
    (hf : b.elemFlags = 0) (hn : b.count ≠ 0) :
    let p := mutate mem b false b.count.toNat 0 m
    invoke cfg s mem (.batch .update b) =
      ⟨s.save ref.id p.map, p.mem, .batch .update { b with count := p.count.toUInt32 }, p.rc⟩ := by
  change byFd cfg s mem (.batch .update b) b.fd false true = _
  simp [byFd, hd, batch, hw, ht, hf, hn, beq_false_of_ne]

private theorem remove_row (m t : State) (k v : Bytes) (hh : m.spec.isHash)
    (h : m.readBuffer k true = .ok (t, v)) :
    m.delete k = .ok t ∧ t.spec = m.spec := by
  have hs : m.spec.isSequence = false := by
    simp_all [Maps.Spec.isHash, Maps.Spec.isSequence]
    grind
  cases hv : m.view k <;> simp [State.readBuffer, hs, hh, hv, State.delete,
    bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  simp [State.delete, hh, hv, ← h.1]

theorem bucket_removal (ks : List Bytes) (m t : State) (vs : Bytes)
    (hh : m.spec.isHash) (h : takeBucket true ks m = .ok (t, vs)) :
    t.view = fun q => if q ∈ ks then none else m.view q := by
  induction ks generalizing m vs with
  | nil => cases h; simp
  | cons k ks ih =>
    cases hu : m.readBuffer k true with
    | error e => simp [takeBucket, hu, bind, Except.bind] at h
    | ok r =>
      obtain ⟨u, v⟩ := r
      obtain ⟨hd, hs⟩ := remove_row _ _ _ _ hh hu
      cases ht : takeBucket true ks u with
      | error e => simp [takeBucket, hu, ht, bind, Except.bind] at h
      | ok pair =>
        obtain ⟨w, ws⟩ := pair
        simp [takeBucket, hu, ht, bind, Except.bind, pure, Except.pure] at h
        obtain ⟨rfl, _⟩ := h
        rw [ih u ws (by rw [hs]; exact hh) ht, Maps.delete_refines _ _ _ hd]
        funext q
        by_cases hq : q ∈ ks <;> simp [hq]

private theorem finish_bound (b : Batch) (p : Progress) (c : Bytes) (rc : Option Int) :
    (finish b p c rc).count ≤ p.count := by
  unfold finish
  split <;> grind

private theorem copies_bound (b : Batch) (p : Progress) (ks vs : Bytes) (rows : Nat) :
    (copyRows b p ks vs rows).count ≤ p.count + rows := by
  unfold copyRows
  grind

private theorem array_bound (b : Batch) (n : Nat) (p : Progress) (prev : Option Bytes) :
    (arrayLookup b n p prev).count ≤ p.count + n := by
  induction n generalizing p prev with
  | zero => apply finish_bound
  | succ n ih =>
    simp only [arrayLookup]
    grind [finish_bound, copies_bound]

private theorem hash_bound (b : Batch) (hash : Bytes → Nat) (del : Bool) (n i : Nat)
    (p : Progress) (hp : p.count ≤ b.count.toNat) :
    (hashLookup b hash del n i p).count ≤ b.count.toNat := by
  induction n generalizing i p with
  | zero => exact Nat.le_trans (finish_bound ..) hp
  | succ n ih =>
    simp only [hashLookup]
    grind [finish_bound, copies_bound]

private theorem lookup_bound (m : State) (mem : Memory) (b : Batch) (hash : Bytes → Nat)
    (del : Bool) : (lookupBatch m mem b hash del).count ≤ b.count.toNat := by
  simp only [lookupBatch]
  grind [array_bound, hash_bound]

theorem batch_bound (m : State) (mem : Memory) (op : Maps.BatchOp)
    (b : Batch) (hash : Bytes → Nat) :
    (batch m mem op b hash).count ≤ b.count.toNat := by
  have hw := (mutate_prefix mem b (op == .delete) b.count.toNat 0 m).2.1
  unfold batch
  grind [lookup_bound]

theorem bucket_retry (b : Batch) (hash : Bytes → Nat) (del : Bool) (n i : Nat)
    (p : Progress) (out : Memory) (ha : p.map.spec.isArray = false)
    (full : (bucketKeys p.map hash i).length > b.count.toNat - p.count)
    (ho : p.mem.write b.outBatch (Maps.little 4 i) = some out) :
    hashLookup b hash del (n+1) i p =
      ⟨p.map, out, p.count, if p.count == 0 then some (-28) else some 0⟩ := by
  simp [hashLookup, full, finish, ha, ho]

end Silmaril.Proofs.Machine.BPF.Syscall
