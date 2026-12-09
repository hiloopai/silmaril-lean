module

public import Silmaril.Machine.BPF.Syscall.Objects

public section
namespace Silmaril.Proofs.Machine.BPF.Syscall
open Silmaril.Machine.BPF.Syscall Silmaril.Machine.BPF.Maps

theorem nextId_least (s : Store) (start id : UInt32) (h : s.nextId true start = .ok id) :
    start < id ∧ id ∈ s.maps.map Prod.fst ∧
      ∀ j ∈ s.maps.map Prod.fst, start < j → id ≤ j := by
  simp [Store.nextId] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i _ x he
  cases h
  rw [List.min?_eq_some_iff] at he
  simp only [List.mem_filter, decide_eq_true_eq] at he
  grind

private theorem lookup_save (xs : List (UInt32 × State)) (id j : UInt32) (m : State) :
    (xs.map fun p => if p.1 = id then (id, m) else p).lookup j =
      (xs.lookup j).map (fun old => if j = id then m else old) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨k,v⟩ := p
    by_cases eq : k = id <;> by_cases hj : j = k <;> simp_all [List.lookup, beq_false_of_ne]

theorem resolve_save (s : Store) (fd id : UInt32) (ref : Fd) (m old : State)
    (h : s.resolve fd = some (ref, old)) :
    (s.save id m).resolve fd = some (ref, if ref.id = id then m else old) := by
  simp [Store.resolve, Option.bind_eq_some_iff] at h
  simp [Store.resolve, Store.save, lookup_save, h.1, h.2]

theorem dup_resolves (s t : Store) (fd copy : UInt32) (ref : Fd) (m : State)
    (h : s.resolve fd = some (ref, m)) (dup : s.dup fd = .ok (t, copy)) :
    t.resolve copy = some (ref, m) ∧ t.resolve fd = some (ref, m) := by
  simp [Store.resolve, Option.bind_eq_some_iff] at h
  simp [Store.dup, Store.attach, h.1] at dup
  split at dup <;> try contradiction
  cases dup
  by_cases he : fd = s.nextFd <;> simp [Store.resolve, List.lookup, beq_false_of_ne, h.1, h.2, he]

theorem close_lifetime (s t : Store) (fd : UInt32) (ref : Fd)
    (hf : s.fds.lookup fd = some ref) (hc : s.close fd = .ok t) :
    fd ∉ t.fds.map Prod.fst ∧
      (if t.fds.any (·.2.id == ref.id) then t.maps = s.maps
       else ref.id ∉ t.maps.map Prod.fst) := by
  simp [Store.close, hf, pure, Except.pure] at hc
  cases hc
  constructor
  · simp
  · dsimp only
    split <;> simp_all

theorem open_resolves (s t : Store) (id flags fd : UInt32) (m : State)
    (hm : s.maps.lookup id = some m) (ho : s.openId true id flags = .ok (t, fd)) :
    ∃ access, Access.ofFlags flags = some access ∧ t.resolve fd = some (⟨id, access⟩, m) := by
  simp [Store.openId, hm, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ho
  split at ho <;> try contradiction
  cases h : Access.ofFlags flags <;> simp [h, Store.attach] at ho
  split at ho <;> try contradiction
  cases ho
  simp [Store.resolve, List.lookup, hm]

end Silmaril.Proofs.Machine.BPF.Syscall
