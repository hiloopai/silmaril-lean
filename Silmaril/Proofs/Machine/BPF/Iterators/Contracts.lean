module

public import Silmaril.Machine.BPF.Iterators.Defs
public import Silmaril.Machine.BPF.Loops.Thms

public section

namespace Silmaril.Proofs.Machine.BPF.Iterators

open Silmaril.Machine.BPF
open Loops Iterators
variable {α σ : Type}

theorem next_held (it : Snapshot α) (q : Position α) :
    let (x, pos) := it.next q
    it.held pos = x.bind (fun v => (it.hold v).map fun h => (h, v)) := by
  unfold Snapshot.next
  cases q.rest.pull with
  | some pair => cases pair; rfl
  | none => cases it.family.restarts <;> rfl

theorem pull_decreases (it : Snapshot α) :
    Decreases it.pull (fun q => q.rest.size) := by
  intro q x q' hp
  cases h : q.rest.pull with
  | none => simp [Snapshot.pull, Snapshot.next, h] at hp
  | some pair =>
    obtain ⟨v, rest⟩ := pair
    simp [Snapshot.pull, Snapshot.next, h] at hp
    rw [← hp.2]
    exact cursor_decreases q.rest v rest h

theorem changing_decreases (it : Snapshot α) (update : α → Cursor α → Cursor α)
    (bound : ∀ x rest, (update x rest).size ≤ rest.size) :
    Decreases (it.changing update) (fun q => q.rest.size) := by
  intro q x q' hp
  cases h : it.pull q with
  | none => simp [Snapshot.changing, h] at hp
  | some pair =>
    obtain ⟨v, pos⟩ := pair
    simp [Snapshot.changing, h] at hp
    rw [← hp.2]
    exact Nat.lt_of_le_of_lt (bound v pos.rest) (pull_decreases it q v pos h)

theorem drive_snapshot (it : Snapshot α) (f : Body α σ)
    (fuel seen : Nat) (q : Position α) (s : σ) (enough : q.rest.size < fuel) :
    drive it.pull f fuel seen (.active q) s = some (walk f q.rest.view seen s, .free) := by
  induction fuel generalizing seen q s with
  | zero => omega
  | succ n ih =>
    have hv := cursor_step q.rest
    cases h : q.rest.pull with
    | none =>
      rw [h] at hv
      simp [drive, Slot.next, Slot.destroy, Snapshot.pull, Snapshot.next, h, hv, walk]
    | some pair =>
      obtain ⟨x, rest⟩ := pair
      rw [h] at hv
      have dec := cursor_decreases q.rest x rest h
      simp only [drive, Slot.next, Snapshot.pull, Snapshot.next, h, Option.map_some, hv, walk]
      obtain ⟨c, t⟩ := f x s
      cases c with
      | stop => rfl
      | more => exact ih (seen + 1) ⟨rest, some x⟩ t (show rest.size < n by omega)

theorem snapshot_scope (it : Snapshot α) (cfg : Config) (ctx : Context)
    (enabled : it.family.enabled cfg = true) (allowed : it.family.contextOK ctx = true)
    (f : Body α σ) (s : σ) :
    (it.init cfg ctx .free).bind (fun result =>
      drive it.pull f (it.created.cursor.size + 1) 0 result.2 s) =
        some (bpfForEach it.created f s, .free) := by
  simp only [Snapshot.init, enabled, allowed, Bool.true_and, ↓reduceIte, Slot.new,
    Option.map_some, Option.bind_some, forEach_view]
  exact drive_snapshot it f _ 0 it.start s (Nat.lt_succ_self _)

theorem forest_perm (tree : Forest α) : tree.pre.Perm tree.post := by
  induction tree with
  | nil => exact .refl []
  | node x cs ss hc hs =>
    exact ((hc.append hs).cons x).trans (List.perm_middle.symm)

theorem taskVma_mem (m : Mmap) (vs : List Vma) (addr : UInt64) (v : Vma) :
    v ∈ (taskVmaNew m vs addr).created.cursor.view ↔
      m.allocated = true ∧ m.hasMm = true ∧ m.busy = false ∧ v ∈ vs ∧ addr < v.limit := by
  unfold taskVmaNew
  cases m.allocated <;> cases m.hasMm <;> cases m.busy <;>
    simp [Snapshot.error, Created.empty, Cursor.view, vmasFrom]

theorem findVma_hit (present : Bool) (m : Mmap) (vs : List Vma) (addr flags : UInt64)
    (cb : Vma → σ → σ) (s : σ) (h : (findVma present m vs addr flags cb s).rc = 0) :
    ∃ v ∈ vs, v.start ≤ addr ∧ addr < v.limit ∧
      (findVma present m vs addr flags cb s).state = cb v s := by
  unfold findVma at h ⊢
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all
  cases hh : (vmasFrom vs addr).head? with
  | none => simp [hh] at h
  | some v =>
    have hm := List.mem_of_head? hh
    simp [vmasFrom] at hm
    by_cases hc : v.start ≤ addr
    · exact ⟨v, hm.1, hc, hm.2, by simp [hc]⟩
    · simp [hh, hc] at h

theorem bits_agree (words : Array UInt64) :
    (Iterators.bitsNew words true true true 0).created = Loops.bitsNew words := by
  unfold Iterators.bitsNew Loops.bitsNew
  simp [Snapshot.error]
  split <;> simp_all
  split <;> simp_all

theorem target_progress (t : Target) (live : α → Bool) (p : Program α σ)
    (q : Session α) (s : σ) (active : q.finished = false) :
    let r := t.tick live p q s
    r.session.id = q.id ∧
      ((r.rc = 0 ∧ r.session.remaining < q.remaining) ∨
       (r.rc = -11 ∧ r.session = q ∧ r.output = [] ∧ t ≠ .cgroup)) := by
  simp only [Target.tick, active, Bool.false_eq_true, ↓reduceIte]
  cases pending : q.pending with
  | nil =>
    simp only []
    split <;> simp [Loops.tick, Session.remaining, active, pending]
  | cons x xs =>
    simp only []
    split
    · simp [Session.remaining, active, pending]
    split
    · generalize (if live x then p q.id q.seqNum (some x) s else (.accept, [], s)) = result
      obtain ⟨d, bytes, state⟩ := result
      cases d <;> simp [Session.remaining, active, pending]
    · obtain ⟨same, ok | retry⟩ := Loops.tick_progress p q s active
      · exact ⟨same, .inl ⟨ok.1, by omega⟩⟩
      · exact ⟨same, .inr ⟨retry.1, retry.2.1, retry.2.2, by assumption⟩⟩

theorem target_finish (t : Target) (live : α → Bool) (p : Program α σ)
    (accept : t ≠ .cgroup → ∀ id seq x s, (p id seq (some x) s).1 = .accept)
    (k : Nat) (q : Session α) (s : σ) (enough : q.remaining ≤ k) :
    (t.attempts live p k q s).1.finished = true := by
  induction k generalizing q s with
  | zero => cases h : q.finished <;> simp [Target.attempts, Session.remaining, h] at *
  | succ k ih =>
    rw [Target.attempts]
    apply ih
    cases h : q.finished with
    | true => simp [Target.tick, h, Session.remaining]
    | false =>
      obtain ⟨_, ok | retry⟩ := target_progress t live p q s h
      · omega
      · obtain ⟨err, _, _, ordinary⟩ := retry
        simp only [Target.tick, h, Bool.false_eq_true, ↓reduceIte, ordinary] at err
        cases hh : q.pending with
        | nil => simp [hh, Loops.tick, h] at err; split at err <;> simp at err
        | cons x xs =>
          simp only [hh] at err
          split at err <;> simp [Loops.tick, h, hh, accept ordinary] at err

theorem target_agrees (t : Target) (ordinary : t ≠ .cgroup) (trailer : t ≠ .dmabuf)
    (p : Program α σ) (q : Session α) (s : σ) :
    t.tick (fun _ => true) p q s = Loops.tick p q s := by
  cases h : q.finished with
  | true => simp [Target.tick, Loops.tick, h]
  | false => cases hp : q.pending <;> simp [Target.tick, h, hp, ordinary, trailer]

end Silmaril.Proofs.Machine.BPF.Iterators
