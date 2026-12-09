module

public import Silmaril.Machine.BPF.Maps.Defs

public section
namespace Silmaril.Proofs.Machine.BPF.Maps
open Silmaril.Machine.BPF.Maps

theorem stride_bounds (n : Nat) : n ≤ stride n ∧ stride n < n + 8 ∧ stride n % 8 = 0 := by
  unfold stride
  omega

theorem slots_roundtrip (n : Nat) (vs : Slots) (h : ∀ v ∈ vs, v.length = n) :
    (pack n vs).length = stride n * vs.length ∧ unpack n vs.length (pack n vs) = vs := by
  induction vs with
  | nil => simp [pack, unpack]
  | cons v vs ih =>
    have hv := h v (by simp)
    obtain ⟨hlen, hback⟩ := ih (fun w hw => h w (by simp [hw]))
    have hs := (stride_bounds n).1
    let block := v ++ List.replicate (stride n - n) (0 : UInt8)
    have hb : block.length = stride n := by simp [block, hv, hs]
    change (block ++ pack n vs).length = _ ∧
      unpack n (vs.length + 1) (block ++ pack n vs) = v :: vs
    have ht : (block ++ pack n vs).take n = v := by simp [block, ← hv]
    simp [unpack, ht, ← hb, hback, hlen, Nat.mul_add, Nat.add_comm]

variable {α : Type}

theorem get_remove (xs : Table α) (k q : Bytes) :
    Table.get (Table.remove xs k) q = if q = k then none else Table.get xs q := by
  induction xs with
  | nil => simp [Table.remove, Table.get]
  | cons e xs ih =>
    obtain ⟨a, v⟩ := e
    unfold Table.remove at *
    by_cases h : a = k <;> by_cases hq : q = k <;> simp [Table.get, ih, h, hq] <;> grind

theorem get_put (xs : Table α) (k q : Bytes) (v : α) :
    Table.get (Table.put xs k v) q = if q = k then some v else Table.get xs q := by
  simp [Table.put, Table.get, get_remove]
  grind

private theorem checked_key (m : State) (k : Bytes) (vs : Slots) (f : UInt64)
    (h : m.checkPut k vs f = .ok ()) : m.validKey k := by
  unfold State.checkPut at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> simp_all

theorem put_refines (m : State) (k : Bytes) (vs : Slots) (f : UInt64) :
    (m.put k vs f).map State.view =
      (m.checkPut k vs f).map (fun _ q => if q = k then some vs else m.view q) := by
  cases h : m.checkPut k vs f with
  | error _ => rw [State.put, h]; rfl
  | ok u =>
    have hk := checked_key m k vs f h
    rw [State.put, h]
    apply congrArg Except.ok
    funext q
    change (if !m.validKey q then none else
      match Table.get (Table.put m.table k vs) q with
      | some ws => some ws
      | none => if m.spec.isArray then some m.zeroSlots else none) = _
    by_cases he : q = k <;> simp [get_put, he, hk, State.view]
    rfl

theorem delete_refines (m m' : State) (k : Bytes) (h : m.delete k = .ok m') :
    m'.view = fun q => if q = k then none else m.view q := by
  unfold State.delete at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  have ha : m.spec.isArray = false := by
    simp_all [Spec.isHash, Spec.isArray]
    grind
  funext q
  by_cases he : q = k <;> simp [State.view, State.validKey, State.capacity, get_remove, he, ha]

private theorem put_success (m m' : State) (k : Bytes) (vs : Slots) (f : UInt64)
    (h : m.put k vs f = .ok m') :
    m.checkPut k vs f = .ok () ∧ m' = { m with table := Table.put m.table k vs } := by
  cases hc : m.checkPut k vs f <;> rw [State.put, hc] at h
  · contradiction
  · cases h
    exact ⟨rfl, rfl⟩

theorem lane_refines (m m' : State) (k v : Bytes) (i j : Nat) (f : UInt64)
    (h : m.updateLane k i v f = .ok m') :
    (ValueRef.mk k j).read m' = if i = j then some v else ((m.view k).getD m.zeroSlots)[j]? := by
  simp only [State.updateLane] at h
  split at h <;> try contradiction
  have hc := (put_success _ _ _ _ _ h).1
  have hp := put_refines m k (((m.view k).getD m.zeroSlots).set i v) f
  rw [h, hc] at hp
  have eq := congrFun (Except.ok.inj hp) k
  have hi : i < ((m.view k).getD m.zeroSlots).length := by omega
  simp [ValueRef.read, eq, List.getElem?_set, hi]

theorem put_unique (xs : Table α) (k : Bytes) (v : α)
    (h : (xs.map Prod.fst).Nodup) : ((Table.put xs k v).map Prod.fst).Nodup := by
  apply List.nodup_cons.mpr
  constructor
  · simp [Table.remove]
  · exact (List.filter_sublist.map Prod.fst).nodup h

private theorem remove_shorter (xs : Table α) (k : Bytes) (h : (Table.get xs k).isSome) :
    (Table.remove xs k).length < xs.length := by
  induction xs with
  | nil => simp [Table.get] at h
  | cons e xs ih =>
    obtain ⟨a, v⟩ := e
    by_cases he : a = k
    · simp [Table.remove, he]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · simp [Table.get, he] at h
      simpa [Table.remove, he] using ih h

theorem hash_capacity (m m' : State) (k : Bytes) (vs : Slots) (flags : UInt64)
    (ha : m.spec.isArray = false) (hb : m.table.length ≤ m.capacity)
    (h : m.put k vs flags = .ok m') : m'.table.length ≤ m'.capacity := by
  obtain ⟨hc, rfl⟩ := put_success _ _ _ _ _ h
  change (Table.remove m.table k).length + 1 ≤ m.capacity
  by_cases hp : (Table.get m.table k).isSome
  · have := remove_shorter m.table k hp
    omega
  · have hlen : (Table.remove m.table k).length ≤ m.table.length := List.length_filter_le _ _
    simp [State.checkPut, ha, hashCheck, hp] at hc
    grind

theorem push_capacity (m m' : State) (v : Bytes) (flags : UInt64)
    (hpos : m.capacity > 0) (hb : m.items.length ≤ m.capacity)
    (h : m.push v flags = .ok m') : m'.items.length ≤ m'.capacity := by
  unfold State.push at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  · cases h
    simpa [State.capacity] using Nat.succ_le_of_lt ‹m.items.length < m.capacity›
  · split at h <;> try contradiction
    cases h
    simp only [List.length_append, List.length_drop, List.length_singleton]
    change m.items.length - 1 + 1 ≤ m.capacity
    omega

theorem hash_refines (m : State) (k : Bytes) (vs : Slots) (f : UInt64)
    (hash : m.spec.isHash) (key : k.length = m.spec.keySize.toNat)
    (lanes : vs.length = m.lanes) (sizes : ∀ v ∈ vs, v.length = m.width) :
    (m.put k vs f).map State.view =
      (hashCheck (m.view k).isSome m.table.length m.capacity f).map
        (fun _ q => if q = k then some vs else m.view q) := by
  rw [put_refines]
  have ha : m.spec.isArray = false := by
    simp_all [Spec.isHash, Spec.isArray]
    grind
  have hvs : vs.any (fun v => v.length != m.width) = false := by
    simp_all
  cases hx : Table.get m.table k <;> by_cases hf : f > exist <;>
    simp [State.checkPut, State.view, State.validKey, hash, key, lanes, hvs,
      hashCheck, ha, hx, hf]

theorem array_refines (m : State) (k : Bytes) (vs : Slots) (f : UInt64)
    (arr : m.spec.isArray) (key : k.length = m.spec.keySize.toNat)
    (lanes : vs.length = m.lanes) (sizes : ∀ v ∈ vs, v.length = m.width) :
    (m.put k vs f).map State.view =
      if f > exist then .error .invalid
      else if unsigned k ≥ m.capacity then .error .tooBig
      else if f = noExist then .error .exists
      else .ok (fun q => if q = k then some vs else m.view q) := by
  rw [put_refines]
  have hh : m.spec.isHash = false := by
    simp_all [Spec.isHash, Spec.isArray]
    grind
  have hvs : vs.any (fun v => v.length != m.width) = false := by simp_all
  simp [State.checkPut, State.validKey, arr, key, lanes, hvs, hh]
  split <;> simp_all [Except.map] <;> grind

theorem percpu_update (m : State) (k : Bytes) (vs : Slots) (f : UInt64)
    (cpu : m.spec.perCpu) (count : vs.length = m.cpus) (sizes : ∀ v ∈ vs, v.length = m.width) :
    m.updateBuffer k (pack m.width vs) f = m.put k vs f := by
  have hs : m.spec.isSequence = false := by
    simp_all [Spec.perCpu, Spec.isSequence]
    grind
  obtain ⟨hlen, hback⟩ := slots_roundtrip _ _ sizes
  simp [State.updateBuffer, State.bufferSize, hs, cpu, ← count, hlen, hback]

theorem outer_refines (m m' : Outer) (resolve : Directory) (k : Bytes) (fd : UInt32)
    (f : UInt64) (h : m.update resolve k fd f = .ok m') :
    ∃ ref, resolve fd = some ref ∧ m.template.acceptsInner ref.spec ∧
      m'.lookupId k = .ok (u32 ref.id) ∧
      m'.lookup = (fun q => if q = k then some ref else m.lookup q) := by
  unfold Outer.update at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  have hx : ∃ ref, resolve fd = some ref ∧ m.template.acceptsInner ref.spec ∧
      m' = { m with table := Table.put m.table k ref } := by
    cases he : resolve fd with
    | none => grind
    | some ref =>
      refine ⟨ref, rfl, ?_⟩
      grind
  obtain ⟨ref, hr, hc, rfl⟩ := hx
  refine ⟨ref, hr, hc, ?_, ?_⟩
  · simp [Outer.lookupId, Outer.lookup, get_put]
  · funext q
    exact get_put _ _ _ _

end Silmaril.Proofs.Machine.BPF.Maps
