module

public import Silmaril.Proofs.SSA.MemoryDialects.Projection

/-! Recover publication ranks by walking a drained TSO path backwards. -/

@[expose] public section
namespace Silmaril.Proofs.SSA.MemoryDialects.History
open Silmaril.SSA.MemoryDialects Silmaril.SSA.MemoryDialects.History

variable {V : Type}

abbrev Queues (V : Type) := Holder → List (Write V)

def entries (q : Nat → Buffer V) : Holder → Buffer V
  | .thread t => q t
  | _ => []

structure Ranking (n : Nat) (q : Queues V) (buf : Nat → Buffer V) : Prop where
  erased : ∀ h, (q h).map erase = entries buf h
  sorted : ∀ h, (q h).Pairwise (fun x y => x.rank < y.rank)
  future : ∀ h x, x ∈ q h → n ≤ x.rank
  exclusive : ∀ h k x y, x ∈ q h → y ∈ q k → x.rank = y.rank → h = k

variable {n : Nat} {q : Queues V} {buf : Nat → Buffer V} {t a : Nat} {v : V}

theorem Ranking.empty (rank : Ranking n q buf) {h} (eq : entries buf h = []) : q h = [] :=
  List.map_eq_nil_iff.mp ((rank.erased h).trans eq)

private theorem entries_update (buf : Nat → Buffer V) (t : Nat) (ws : Buffer V) :
    entries (Function.update buf t ws) = Function.update (entries buf) (.thread t) ws := by
  funext h
  cases h <;> simp [entries, Function.update_apply]

def push (q : Queues V) (t : Nat) (x : Write V) : Queues V :=
  Function.update q (.thread t) (q (.thread t) ++ [x])

def restore (q : Queues V) (t : Nat) (x : Write V) : Queues V :=
  Function.update q (.thread t) (x :: q (.thread t))

theorem push_mem {h} {x y : Write V} :
    y ∈ push q t x h ↔ y ∈ q h ∨ h = .thread t ∧ y = x := by
  by_cases eq : h = .thread t <;> simp [push, eq]

theorem restore_mem {h} {x y : Write V} :
    y ∈ restore q t x h ↔ y ∈ q h ∨ h = .thread t ∧ y = x := by
  by_cases eq : h = .thread t <;> simp [restore, eq, or_comm]

theorem Ranking.undo_store (rank : Ranking n q (Function.update buf t (buf t ++ [(a,v)]))) :
    ∃ p i, Ranking n p buf ∧ q = push p t ⟨a, v, i⟩ := by
  have shape := rank.erased (.thread t)
  simp only [entries, Function.update_self] at shape
  obtain ⟨ws, ys, eq, old, last⟩ := List.map_eq_append_iff.mp shape
  obtain ⟨⟨a, v, i⟩, rfl, el⟩ := List.map_eq_singleton_iff.mp last
  cases el
  let p := Function.update q (.thread t) ws
  have undo : q = push p t ⟨a, v, i⟩ := by
    simp [p, push, Function.update_idem, ← eq]
  have sub {h} {x : Write V} (mem : x ∈ p h) : x ∈ q h := by
    rw [undo]; exact push_mem.mpr (.inl mem)
  refine ⟨p, i, ⟨?_, ?_, fun h x mem => rank.future h x (sub mem),
    fun h k x y hx hy => rank.exclusive h k x y (sub hx) (sub hy)⟩, undo⟩
  · intro h
    by_cases e : h = .thread t
    · simp [p, e, entries, old]
    · simpa [p, entries_update, e] using rank.erased h
  · intro h
    by_cases e : h = .thread t
    · have sorted := rank.sorted (.thread t)
      rw [eq, List.pairwise_append] at sorted
      simpa [p, e] using sorted.1
    · simpa [p, e] using rank.sorted h

theorem Ranking.undo_flush {rest : Buffer V}
    (rank : Ranking (n+1) q (Function.update buf t rest)) (head : buf t = (a,v) :: rest) :
    Ranking n (restore q t ⟨a, v, n⟩) buf := by
  constructor
  · intro h
    by_cases eq : h = .thread t
    · subst h
      simp [restore, rank.erased, entries, erase, head]
    · simpa [restore, entries_update, eq] using rank.erased h
  · intro h
    by_cases eq : h = .thread t
    · subst h
      simp only [restore, Function.update_self, List.pairwise_cons]
      exact ⟨rank.future _, rank.sorted _⟩
    · simpa [restore, eq] using rank.sorted h
  · intro h x hx
    rcases restore_mem.mp hx with mem | ⟨_, rfl⟩
    · exact Nat.le_trans (Nat.le_succ n) (rank.future h x mem)
    · exact le_rfl
  · intro h k x y hx hy eq
    rcases restore_mem.mp hx with mx | ⟨rfl, rfl⟩ <;>
      rcases restore_mem.mp hy with my | ⟨rfl, rfl⟩
    · exact rank.exclusive _ _ _ _ mx my eq
    · exact (Nat.ne_of_gt (rank.future _ _ mx) eq).elim
    · exact (Nat.ne_of_gt (rank.future _ _ my) eq.symm).elim
    · rfl

end Silmaril.Proofs.SSA.MemoryDialects.History
