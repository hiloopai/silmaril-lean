module

public import Silmaril.SSA.CASContinuation.Defs

public section
namespace SSA.CASContinuation

open RAV
variable {A : Type} {G : Finset A} {V W U T : RA.View A} {m n : Mem A}
    {h j : Hist A} {a : A} {t : ℕ}

theorem ViewEq.refl (V : RA.View A) : ViewEq G V V := fun _ _ => rfl

theorem ViewEq.symm (e : ViewEq G V W) : ViewEq G W V := fun x hx => (e x hx).symm

theorem ViewEq.sup [DecidableEq A] (e : ViewEq G V W) (f : ViewEq G U T) : ViewEq G (V ⊔ U) (W ⊔ T) :=
  fun x hx => congrArg₂ max (e x hx) (f x hx)

theorem ViewEq.set [DecidableEq A] (e : ViewEq G V W) (a : A) (t : ℕ) :
    ViewEq G (V.set a t) (W.set a t) := by
  intro x hx
  rw [RA.View.set_ts, RA.View.set_ts, e x hx]

private theorem rel_symm {α : Type} {r : α → α → Prop}
    (hr : ∀ x y, r x y → r y x) {u v : Option α} (h : Option.Rel r u v) : Option.Rel r v u := by
  cases h with
  | none => exact .none
  | some p => exact .some (hr _ _ p)

private theorem rel_none {α : Type} {r : α → α → Prop}
    {u v : Option α} (h : Option.Rel r u v) : u = none ↔ v = none := by cases h <;> simp

private theorem rel_some {α : Type} {r : α → α → Prop}
    {x : α} {v : Option α} (h : Option.Rel r (some x) v) : ∃ y, v = some y ∧ r x y := by
  cases h with | some p => exact ⟨_, rfl, p⟩

theorem HistEq.symm (e : HistEq G h j) : HistEq G j h :=
  fun t => rel_symm (fun _ _ p => ⟨p.1.symm, p.2.symm⟩) (e t)

theorem HistEq.absent (e : HistEq G h j) (t : ℕ) : h.msg t = none ↔ j.msg t = none :=
  rel_none (e t)

theorem HistEq.first (e : HistEq G h j) : h.firstTs = j.firstTs :=
  le_antisymm (Hist.firstTs_le ((e.absent _).not.mpr j.msg_firstTs_ne))
    (Hist.firstTs_le ((e.absent _).not.mp h.msg_firstTs_ne))

theorem HistEq.last (e : HistEq G h j) : h.lastTs = j.lastTs :=
  le_antisymm (Hist.le_lastTs ((e.absent _).not.mp h.msg_lastTs_ne))
    (Hist.le_lastTs ((e.absent _).not.mpr j.msg_lastTs_ne))

theorem HistEq.latest (e : HistEq G h j) : h.lastVal = j.lastVal ∧ ViewEq G h.lastVw j.lastVw := by
  have p := e h.lastTs
  rw [Hist.msg_lastTs, e.last, Hist.msg_lastTs] at p
  cases p with | some q => exact q

theorem HistEq.reads (e : HistEq G h j) {v : ℕ} {x : Val A × RA.View A} (r : h.Reads v t x) :
    ∃ y, j.Reads v t y ∧ x.1 = y.1 ∧ ViewEq G x.2 y.2 := by
  have p := e t
  rw [r.1] at p
  obtain ⟨y, hy, eq⟩ := rel_some p
  exact ⟨y, ⟨hy, e.last ▸ r.2⟩, eq⟩

theorem HistEq.one (v : Val A) (ht : 0 < t) (e : ViewEq G V W) :
    HistEq G (Hist.one t ht (v, V)) (Hist.one t ht (v, W)) := by
  intro s
  rw [Hist.one_msg, Hist.one_msg]
  split
  · exact .some ⟨rfl, e⟩
  · exact .none

theorem HistEq.add (p : HistEq G h j) (v : Val A) (ht : 0 < t) (e : ViewEq G V W) :
    HistEq G (h.add t ht (v, V)) (j.add t ht (v, W)) := by
  intro s
  rw [Hist.add_msg, Hist.add_msg]
  split
  · exact .some ⟨rfl, e⟩
  · exact p s

theorem MemEq.symm (e : MemEq G m n) : MemEq G n m :=
  fun x => rel_symm (fun _ _ p => ⟨p.1, p.2.symm⟩) (e x)

theorem MemEq.absent (e : MemEq G m n) (x : A) : m.val x = none ↔ n.val x = none :=
  rel_none (e x)

theorem MemEq.get (e : MemEq G m n) (loc : m.val a = some ⟨h⟩) :
    ∃ j, n.val a = some ⟨j⟩ ∧ a ∉ G ∧ HistEq G h j := by
  have p := e a
  rw [loc] at p
  obtain ⟨⟨j⟩, eq, rest⟩ := rel_some p
  exact ⟨j, eq, rest⟩

theorem MemEq.same (fresh : ∀ a ∈ G, m.val a = none) : MemEq G m m := by
  intro a
  cases eq : m.val a with
  | none => exact .none
  | some c =>
    refine .some ⟨fun ha => Option.some_ne_none c (eq.symm.trans (fresh a ha)), fun t => ?_⟩
    cases c.val.msg t with
    | none => exact .none
    | some x => exact .some ⟨rfl, ViewEq.refl _⟩

theorem MemEq.erased (e : MemEq G m n) : erase m = erase n := by
  refine Heap.ext_val (funext fun a => ?_)
  rw [erase_val, erase_val]
  cases eq : m.val a with
  | none => rw [(e.absent a).mp eq]
  | some c =>
    obtain ⟨_, loc, _, p⟩ := e.get eq
    rw [loc]
    exact congrArg some p.latest.1

variable [DecidableEq A]

theorem MemEq.insert (e : MemEq G m n) (ha : a ∉ G) (p : HistEq G h j) :
    MemEq G (m.insert a ⟨h⟩) (n.insert a ⟨j⟩) := by
  intro x
  by_cases hx : x = a
  · subst x
    rw [FMap.val_insert_self, FMap.val_insert_self]
    exact .some ⟨ha, p⟩
  · rw [FMap.val_insert_of_ne _ hx, FMap.val_insert_of_ne _ hx]
    exact e x

theorem MemEq.wr (e : MemEq G m n) (ha : a ∉ G) (v : Val A) (ht : 0 < t) (p : ViewEq G V W) :
    MemEq G (wr m a t ht v V) (wr n a t ht v W) :=
  e.insert ha (HistEq.one v ht (p.set a t))

theorem MemEq.free (e : MemEq G m n) (a : A) : MemEq G (m.erase a) (n.erase a) := by
  intro x
  by_cases hx : x = a
  · subst x
    rw [FMap.val_erase_self, FMap.val_erase_self]
    exact .none
  · rw [FMap.val_erase_of_ne _ hx, FMap.val_erase_of_ne _ hx]
    exact e x

end SSA.CASContinuation
