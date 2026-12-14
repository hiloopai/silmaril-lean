module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Defs

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Proofs

private theorem lookup [DecidableEq α] (xs : Dict α β) (k : α) (v : β) :
    get (put xs k v) k = some v := by
  induction xs with
  | nil => simp [put, get]
  | cons x xs ih =>
    by_cases h : x.1 = k <;> simp_all [put, get]

public theorem link (g : CFG) (s n p : Node) (others : List Node) :
    ∃ l, get (rewire g s n p others).edges (p,s) = some l ∧
      l.kind = (boring p).kind ∧ l.ins = (boring p).ins := by
  unfold rewire add
  dsimp only
  rw [lookup]
  exact ⟨_, rfl, rfl, rfl⟩

private theorem avoid [DecidableEq α] (xs : Dict α β) (k : α) (v : β)
    (Q : α → Prop) (h : ∀ e ∈ xs, Q e.1) (hk : Q k) :
    ∀ e ∈ put xs k v, Q e.1 := by
  induction xs with
  | nil => simpa [put]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    by_cases eq : x.1 = k <;> simp only [put, eq, ↓reduceIte, List.forall_mem_cons]
    · exact ⟨hk,h.2⟩
    · exact ⟨h.1,ih h.2⟩

private def clean (n : Node) (g : CFG) :=
  ∀ e ∈ g.edges, e.1.1 ≠ n ∧ e.1.2 ≠ n

private theorem addClean (h : clean n g) (ha : a ≠ n) (hb : b ≠ n) :
    clean n (add g a b l) :=
  avoid _ _ _ (fun k : Node × Node => k.1 ≠ n ∧ k.2 ≠ n) h ⟨ha,hb⟩

private theorem incoming (xs : Dict (Node × Node) Label) (others : List Node)
    (hn : n ∈ others) (hp : p ≠ n) (h : clean n g) :
    clean n (xs.foldl (fun acc ((a,b),l) =>
      if b = n ∧ a ∉ others then add acc a p l else acc) g) := by
  induction xs generalizing g with
  | nil => exact h
  | cons x xs ih =>
    rcases x with ⟨⟨a,b⟩,l⟩
    rw [List.foldl_cons]
    apply ih
    dsimp only
    split
    · rename_i ok
      exact addClean h (fun eq => ok.2 (eq ▸ hn)) hp
    · exact h

public theorem removed (g : CFG) (s n p : Node) (others : List Node)
    (hn : n ∈ others) (hp : p ≠ n) (hs : s ≠ n) :
    ∀ e ∈ (rewire g s n p others).edges, e.1.1 ≠ n ∧ e.1.2 ≠ n := by
  change clean n _
  unfold rewire
  apply addClean _ hp hs
  apply incoming _ _ hn hp
  intro e he
  exact of_decide_eq_true (List.mem_filter.mp he).2

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Graph.Proofs
