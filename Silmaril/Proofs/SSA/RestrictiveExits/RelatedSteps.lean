module

public import Silmaril.Proofs.SSA.RestrictiveExits.LiveCells

/-! Match each separated post-state by an operational step. Safety of the
machine input is essential when dangling addresses can alias live ones. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Proofs.Allocation

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem match_step (f : SEOp) (D : Finset 𝔸) {w : World 𝔸} {h g g' q q' d : Heap 𝔸}
    (cells : w.Cells h g) {a b : (model 𝔸).ty (sig.esrc f)} (arg : w.ty (sig.esrc f) a b)
    (safe : (model 𝔸).mach.step ⟨f, a⟩ h ≠ none) {z y}
    (pre : q ∈ ((specs 𝔸).sp f).pre b z) (post : q' ∈ ((specs 𝔸).sp f).post b z y)
    (j : Join q d g) (j' : Join q' d g') :
    ∃ u B x h', w ≤ u ∧ (model 𝔸).mach.ActStep ⟨f, a⟩ h B x h' ∧
      Disjoint B D ∧ u.ty (sig.etrg f) x y ∧ u.Cells h' g' := by
  cases f with
  | read =>
    obtain ⟨v, e⟩ := Std.read_ne_none safe
    obtain ⟨b', t, k, r, i⟩ := cells.forth e
    obtain rfl : q = Heap.single b z := pre
    obtain ⟨rfl, rfl⟩ := post
    rw [k.2.symm.trans arg.2, Heap.join_val j (single_val_self _ _)] at i
    cases Option.some.inj i
    obtain rfl := join_func j' j
    refine ⟨w, ∅, v, h, w.refl, ?_, Finset.disjoint_empty_left _, r, cells⟩
    refine ⟨{Res.mk ∅ (v, h)}, ?_, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    change (mach 𝔸).step ⟨SEOp.read, a⟩ h = _
    rw [Std.step_read, e]; rfl
  | write =>
    obtain ⟨a, v⟩ := a
    obtain ⟨b, t⟩ := b
    have ha := Std.write_ne_none safe
    obtain ⟨old, rfl⟩ := pre
    obtain rfl : q' = Heap.single b t := post
    have upd := Heap.join_set j (Heap.not_mem_right j (mem_dom_single b old)) t
    rw [set_single] at upd
    obtain rfl := join_func j' upd
    refine ⟨w, ∅, (), _, w.refl, ?_, Finset.disjoint_empty_left _, trivial,
      cells.update arg.1 arg.2 (fun _ hx k => cells.inj hx ha k arg.1)⟩
    refine ⟨{Res.mk ∅ (PUnit.unit, h.set a v)}, ?_, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    change (mach 𝔸).step ⟨SEOp.write, (a, v)⟩ h = _
    rw [Std.step_write, ite_eq_left ha]; rfl
  | free =>
    have ha := Std.free_ne_none safe
    obtain ⟨old, rfl⟩ := pre
    obtain rfl : q' = emp := post
    have del := Heap.join_erase j (mem_dom_single b old)
    rw [erase_single] at del
    obtain rfl := join_func j' del
    refine ⟨w, ∅, (), _, w.refl, ?_, Finset.disjoint_empty_left _, trivial, cells.erase arg ha⟩
    refine ⟨{Res.mk ∅ (PUnit.unit, h.erase a)}, ?_, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    change (mach 𝔸).step ⟨SEOp.free, a⟩ h = _
    rw [Std.step_free, ite_eq_left ha]; rfl
  | ch =>
    obtain rfl : q = emp := pre
    obtain rfl : q' = emp := post
    obtain rfl := join_func j' j
    refine ⟨w, ∅, y, h, w.refl, ?_, Finset.disjoint_empty_left _, by cases y <;> exact trivial, cells⟩
    refine ⟨_, Std.step_ch a h, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    cases y <;> first | exact Or.inl rfl | exact Or.inr rfl
  | alloc =>
    change Val 𝔸 at a b
    change 𝔸 at y
    obtain rfl : q = emp := pre
    obtain rfl : q' = Heap.single y b := post
    have hy := Heap.not_mem_right j' (mem_dom_single y b)
    have eg : g = d := join_func j (join_comm (join_emp d))
    subst d
    obtain rfl := join_func j' (join_comm (Heap.join_single hy b))
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (w.dom ∪ D ∪ supp h ∪ supp a)
    simp only [Finset.mem_union, not_or] at hx
    obtain ⟨⟨⟨hw, hD⟩, hh⟩, hv⟩ := hx
    obtain ⟨u, m, k⟩ := w.extend hw y
    have c := cells.mono m
    refine ⟨u, {x}, x, h.set x a, m, ?_, Finset.disjoint_singleton_left.mpr hD, k,
      c.update k (World.value_mono m arg) ?_⟩
    · refine ⟨_, Std.step_alloc a h, ⟨x, hh, hv, rfl⟩, ?_, Finset.disjoint_singleton_left.mpr hh⟩
      change {x} ⊆ supp (𝔸 := 𝔸) (x, h.set x a)
      rw [supp_prod, supp_name]
      exact Finset.subset_union_left
    · intro i hi l
      obtain ⟨_, e⟩ := World.Cells.hit hi
      obtain ⟨_, _, p, _, f⟩ := c.forth e
      rw [p.2.symm.trans l.2] at f
      exact (hy (Heap.mem_dom_of_eq_some f)).elim

end Silmaril.SSA.RestrictiveExits.Proofs.Allocation
