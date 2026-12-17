module

public import Silmaril.Proofs.SSA.CASCounterPair.Unfold

/-! The exact roster between fork and join. -/

@[expose] public section
namespace SSA.CASCounterPair.Proofs

open Nom RAV
variable {A : Type} [DecidableEq A] [Infinite A] {l a : A} {p : Phase}
    {f i : Side} {k : ℕ} {u v : Code A} {j : Thr A}

def Live (p : Phase) : Prop := ∀ f, p ≠ .joined f

theorem trying_live (h : p.slot i = .trying k) : Live p := by
  rintro f rfl
  cases i <;> cases f <;> cases h

omit [Infinite A] in
theorem singleton (hs : HasSupp u) (e : (St.init u).tree j = some v) :
    j = Thr.main ∧ v = u := by
  cases j with
  | inl b => cases e
  | inr _ => exact ⟨rfl, Option.some.inj (e.symm.trans (St.tree_init_main hs))⟩

omit [Infinite A] in
theorem result_supp (k : ℕ) : HasSupp (Tree.ret (.num k) : Code A) :=
  ⟨∅, fun π _ => Tree.smul_ret π _⟩

omit [Infinite A] in
theorem pool_live (h : Live p) : p.pool l a =
    (St.init ((p.slot .parent).code l a .parent)).addThr a ((p.slot .child).code l a .child) := by
  cases p <;> first | rfl | exact (h _ rfl).elim

theorem here (h : Live p) (i : Side) :
    (p.pool l a).tree (i.id a) = some ((p.slot i).code l a i) := by
  rw [pool_live h]
  cases i with
  | parent => exact St.tree_init_main (slot_supp ..)
  | child => exact St.tree_addThr_self _ _ (slot_supp ..)

theorem spinning (h : p.slot i = .trying k) :
    (p.pool l a).tree (i.id a) = some (Tree.node (R := (thrSig A (Atomic.asig A)).R)
      ⟨.inl (.inr .cas), (l, Val.num k, Val.num (k + 1))⟩
      (Sum.elim (attempt l a i) fun _ => finish a i (.num k))) := by
  rw [here (trying_live h), h]
  exact congrArg some (round ..)

theorem parent_both (f : Side) :
    ((Phase.both f).pool l a).tree Thr.main = some (finish a .parent (.num f.result)) := by
  have h := here (l := l) (a := a) (p := .both f) (fun _ e => by cases e) .parent
  cases f <;> exact h

theorem ready (f : Side) : ((Phase.both f).pool l a).JoinReady a := by
  have h := here (l := l) (a := a) (p := .both f) (fun _ e => by cases e) .child
  refine St.joinReady_iff.2 ⟨St.mode_addThr_self .., _, h, ?_⟩
  cases f <;> exact .inr ⟨_, rfl⟩

private theorem join_only (live : Live p) (e : p.slot .parent = .finished k)
    (rd : (p.pool l a).JoinReady a) : ∃ f, p = .both f ∧ k = f.result := by
  obtain ⟨_, _, atChild, stop⟩ := St.joinReady_iff.1 rd
  cases sc : p.slot .child with
  | trying n =>
    cases Option.some.inj (atChild.symm.trans (spinning sc))
    exact (not_ended_base _ _ _ stop).elim
  | finished n =>
    cases p with
    | joined f => exact (live _ rfl).elim
    | race => cases e
    | won f | retry f => cases f <;> cases sc; cases e
    | both f => exact ⟨f, rfl, by cases f <;> cases e <;> rfl⟩

-- A legal step can come only from one of the two contenders.
theorem focus (h : (p.pool l a).tree j = some u) :
    (∃ i k, j = i.id a ∧ p.slot i = .trying k ∧ u = attempt l a i (.num k)) ∨
    (∃ k, j = Thr.main ∧ u = finish a .parent (.num k) ∧
      ((p.pool l a).JoinReady a → ∃ f, p = .both f ∧ k = f.result)) ∨
    u = finish a .child (.num 0) ∨ ∃ k, u = Tree.ret (.num k) := by
  by_cases live : Live p
  · have who : ∃ i : Side, j = i.id a := by
      cases j with
      | inr _ => exact ⟨.parent, rfl⟩
      | inl b =>
        by_cases e : b = a
        · exact ⟨.child, congrArg Sum.inl e⟩
        rw [pool_live live, St.tree_addThr_of_ne (Sum.inl_injective.ne e)] at h
        cases h
    obtain ⟨i, rfl⟩ := who
    have eq := Option.some.inj (h.symm.trans (here live i))
    cases slot : p.slot i with
    | trying k => rw [slot] at eq; exact .inl ⟨i, k, rfl, slot, eq⟩
    | finished k =>
      rw [slot] at eq
      cases i with
      | parent => exact .inr (.inl ⟨k, rfl, eq, join_only live slot⟩)
      | child => exact .inr (.inr (.inl eq))
  · obtain ⟨f, rfl⟩ : ∃ f, p = .joined f := by simpa [Live] using live
    exact .inr (.inr (.inr ⟨_, (singleton (result_supp _) h).2⟩))

end SSA.CASCounterPair.Proofs
