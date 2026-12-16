module

public import Silmaril.SSA.RestrictiveExits.Realizes

/-! Converse inclusions for the four standard actions that bind no names.
Compare Neel Krishnaswami's validity proofs in `lean/SSA/Std/Specs.lean`. -/

public section
namespace Silmaril.SSA.RestrictiveExits.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem heap_steps (f : SEOp) (nf : f ≠ .alloc) : Realizes (specs 𝔸) f := by
  cases f with
  | alloc => exact (nf rfl).elim
  | read =>
    rintro (l : 𝔸) (v : Val 𝔸) x q q' d w w' h ⟨eq, rfl⟩ j k
    subst x
    obtain rfl : q = Heap.single l v := h
    have eq := join_func k j
    subst w'
    have hit := Heap.join_val j (single_val_self l v)
    refine ⟨{Res.mk ∅ (v, w)}, ?_, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    change (mach 𝔸).step ⟨SEOp.read, l⟩ w = _
    rw [Std.step_read, hit]; rfl
  | write =>
    rintro ⟨l,v⟩ _ x q q' d w w' ⟨old, rfl⟩ h j k
    obtain rfl : q' = Heap.single l v := h
    have cell := mem_dom_single l old
    have upd := Heap.join_set j (Heap.not_mem_right j cell) v
    rw [set_single] at upd
    obtain rfl := join_func k upd
    refine ⟨{Res.mk ∅ (PUnit.unit, w.set l v)}, ?_, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    change (mach 𝔸).step ⟨SEOp.write, (l,v)⟩ w = _
    rw [Std.step_write, ite_eq_left (mem_dom_left j cell)]
    rfl
  | free =>
    rintro (l : 𝔸) _ x q q' d w w' ⟨old, rfl⟩ h j k
    obtain rfl : q' = emp := h
    have cell := mem_dom_single l old
    have del := Heap.join_erase j cell
    rw [erase_single] at del
    obtain rfl := join_func k del
    refine ⟨{Res.mk ∅ (PUnit.unit, w.erase l)}, ?_, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    change (mach 𝔸).step ⟨SEOp.free, l⟩ w = _
    rw [Std.step_free, ite_eq_left (mem_dom_left j cell)]
    rfl
  | ch =>
    rintro a _ x q q' d w w' h h' j k
    obtain rfl : q = emp := h
    obtain rfl : q' = emp := h'
    have eq := join_func k j
    subst w'
    refine ⟨_, Std.step_ch a w, ?_, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
    cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem alloc_not_realized : ¬ Realizes (specs 𝔸) .alloc := by
  intro h
  let a : 𝔸 := Classical.arbitrary 𝔸
  let v : Val 𝔸 := .num 0
  let c := Heap.single a v
  obtain ⟨O, hs, hm, hb, hd⟩ := h v () a emp c emp emp c rfl rfl (join_emp _) (join_emp _)
  have he := (Std.alloc_mem hs hm hb (Finset.disjoint_empty_left _) hd).1
  exact Finset.notMem_empty a (he.symm ▸ Finset.mem_singleton_self a)

end Silmaril.SSA.RestrictiveExits.Proofs
