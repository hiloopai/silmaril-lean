module

public import Silmaril.Proofs.SSA.RestrictiveExits.Sequential.Transform
public import Silmaril.Proofs.SSA.RestrictiveExits.LiveCells
public import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

/-! Simulate the ordinary separated post by a post avoiding the concrete ghost.
Only the concrete key needs to be fresh for the finite map. -/

@[expose] public section
noncomputable section
namespace Silmaril.SSA.RestrictiveExits.Sequential.Proofs

open _root_.SSA _root_.SSA.Ref _root_.SSA.SepAlg _root_.SSA.Nom _root_.SSA.Std
open RestrictiveExits.Proofs.Allocation (World)
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem looseAction {B : sig.Ty} (f : SEOp) {w : World 𝔸} {h g : Heap 𝔸}
    (c : w.Cells h g) {a b : (model 𝔸).ty (sig.esrc f)} (rel : w.ty (sig.esrc f) a b)
    {P Q : Family (Heap 𝔸) ((model 𝔸).ty (sig.etrg f))}
    (next : ∀ {u : World 𝔸} {x y h' g'}, w ≤ u → u.ty (sig.etrg f) x y →
      u.Cells h' g' → h' ∈ P x → g' ∈ Q y)
    (pre : h ∈ action (specs 𝔸) B f a P) :
    g ∈ action (specs 𝔸) .unit f b Q := by
  obtain ⟨z, v, q, d, hq, hd, j⟩ := pre
  cases f with
  | read =>
    obtain rfl : q = Heap.single a z := hq
    obtain ⟨b', t, k, r, i⟩ := c.forth (Heap.join_val j (single_val_self _ _))
    rw [k.2.symm.trans rel.2] at i
    have s := join_comm (join_erase_single i)
    refine ⟨t, (), _, _, rfl, ?_, s⟩
    rintro y _ q' ⟨rfl, rfl⟩ g' j'
    obtain rfl := join_func j' s
    exact next w.refl r c (hd z (fun e => by cases e) _ ⟨rfl, rfl⟩ _ j)
  | write =>
    obtain ⟨a, x⟩ := a
    obtain ⟨b, y⟩ := b
    obtain ⟨old, rfl⟩ := hq
    have e := Heap.join_val j (single_val_self a old)
    obtain ⟨b', t, k, _, i⟩ := c.forth e
    rw [k.2.symm.trans rel.1.2] at i
    have s := join_comm (join_erase_single i)
    refine ⟨(), (), _, _, ⟨t, rfl⟩, ?_, s⟩
    rintro _ _ q' rfl g' j'
    have l := Heap.join_set j (Heap.not_mem_right j (mem_dom_single a old)) x
    have m := Heap.join_set s (Heap.not_mem_right s (mem_dom_single b t)) y
    rw [set_single] at l m
    obtain rfl := join_func j' m
    exact next w.refl trivial (c.update rel.1 rel.2
      (fun _ hx k => c.inj hx (Heap.mem_dom_of_eq_some e) k rel.1))
      (hd () (fun e => by cases e) _ rfl _ l)
  | free =>
    obtain ⟨old, rfl⟩ := hq
    have e := Heap.join_val j (single_val_self a old)
    obtain ⟨b', t, k, _, i⟩ := c.forth e
    rw [k.2.symm.trans rel.2] at i
    refine ⟨(), (), _, _, ⟨t, rfl⟩, ?_, join_comm (join_erase_single i)⟩
    rintro _ _ q' rfl g' j'
    obtain rfl := join_func j' (join_comm (join_emp _))
    have l := Heap.join_erase j (mem_dom_single a old)
    rw [erase_single] at l
    exact next w.refl trivial (c.erase rel (Heap.mem_dom_of_eq_some e))
      (hd () (fun e => by cases e) _ rfl _ l)
  | ch =>
    obtain rfl : q = emp := hq
    refine ⟨(), (), emp, g, rfl, ?_, join_comm (join_emp g)⟩
    rintro y _ q' rfl g' j'
    obtain rfl := join_func j' (join_comm (join_emp g))
    exact next w.refl (by cases y <;> exact trivial) c (hd y (fun e => by cases e) _ rfl _ j)
  | alloc =>
    change Val 𝔸 at a b
    obtain rfl : q = emp := hq
    have he := join_func j (join_comm (join_emp d))
    subst d
    refine ⟨(), (), emp, g, rfl, ?_, join_comm (join_emp g)⟩
    rintro y _ q' rfl g' j'
    change 𝔸 at y
    have hy := Heap.not_mem_right j' (mem_dom_single y b)
    obtain rfl := join_func j' (join_comm (Heap.join_single hy b))
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (w.dom ∪ h.dom ∪ supp v)
    simp only [Finset.mem_union, not_or] at hx
    obtain ⟨⟨hw, hh⟩, hv⟩ := hx
    obtain ⟨u, m, k⟩ := w.extend hw y
    have fr : Disjoint (supp (𝔸 := 𝔸) x) (supp v) := by
      rw [supp_name]; exact Finset.disjoint_singleton_left.mpr hv
    refine next m k ((c.mono m).update k (World.value_mono m rel) ?_)
      (hd x (fun _ => fr) _ rfl _ (join_comm (Heap.join_single hh a)))
    intro i hi l
    obtain ⟨_, e⟩ := World.Cells.hit hi
    obtain ⟨_, _, p, _, f⟩ := (c.mono m).forth e
    rw [p.2.symm.trans l.2] at f
    exact (hy (Heap.mem_dom_of_eq_some f)).elim

end Silmaril.SSA.RestrictiveExits.Sequential.Proofs
