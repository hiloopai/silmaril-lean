module

public import Silmaril.SSA.AssertionIdeas.Calls.Defs

/-! # Exactness on extensions, and the boundary of the promotion theorem -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas.Promotion

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Promotion
open Silmaril.SSA.AssertionPowerset Silmaril.Relational.UB _root_.SSA.SepAlg

/-- To use a strictly local instruction on a larger visible heap
it suffices to check strict locality on its specified footprint. -/
theorem exact_extension {H X : Type} [_root_.SSA.SepAlg H] {P : Set H} {f : Beh H X}
    (ex : Exact P f) {a b h : H} (m : a ∈ P) (j : Join a b h) : Exact {h} f := by
  have out (x : X) (t : H) : Out f h x t ↔ ∃ s, Out f a x s ∧ Join s b t := by
    unfold Out
    rw [(exact_iff _ _).mp ex a m b h j]
    rfl
  rintro _ rfl g w split Q
  obtain ⟨bg, bgj, total⟩ := join_assoc j split
  rw [ex a m bg w total Q]
  constructor
  · intro ok x t ht v hv
    obtain ⟨s, hs, sj⟩ := (out x t).mp ht
    obtain ⟨u, hu, hv'⟩ := join_assoc sj hv
    exact ok x s hs v (join_func hu bgj ▸ hv')
  · intro ok x s hs v hv
    obtain ⟨t, tj, tv⟩ := join_assoc' hv bgj
    exact ok x t ((out x t).mpr ⟨s, hs, tj⟩) v tv

variable {L V : Type} [DecidableEq L]

/-- No address is lost, although the composite visible operation
allocate/free/return is not strictly local. -/
theorem with_temporary [Infinite L] (v : V) :
    allocated temporaryBlock () v = Heap.temporary (L := L) v := by
  let I : Post (Heap L V) (Unit × V) := fun _ => Set.univ
  let Q : Post (Heap L V) L := fun _ => Set.univ
  have ok (x : Unit) (w : V) (g : Heap L V) (_ : g ∈ I (x, w)) :
      Checked I Q (temporaryBlock x) w g := by
    refine .read (.call (exact_extension (Heap.op_exact (.alloc w)) rfl (join_comm (join_emp g))) ?_)
    intro l t o
    have j : Join (Heap.cell l w) g t := Heap.union_cell.mpr o
    exact .call (exact_extension (Heap.op_exact (.free l)) ⟨w, rfl⟩ j)
      (fun _ _ _ => .exit (Set.mem_univ _))
  have e : allocated temporaryBlock () v = parameterized temporaryBlock ((), v) :=
    funext fun h => (promote ok () v).agrees (Set.mem_univ h)
  rw [e, parameterized, dagger_fix]
  simp only [temporaryBlock, promoted, seq_assoc, ret_seq, Sum.elim_inl, Heap.temporary]

/-- Ordinary locality does not suffice to delete the private cell.
On the empty heap the source has no results and the target returns. -/
theorem local_insufficient (v : V) :
    Local (Ghost.guard {Heap.empty (L := L) (V := V)} (ret ())) ∧
    allocated (L := L) emptyTest () v Heap.empty = ⊥ ∧
    parameterized (L := L) emptyTest ((), v) Heap.empty = ret () Heap.empty := by
  refine ⟨Flow.emp_local, ?_, ?_⟩
  · apply wp_ext
    intro R
    simp only [allocated, seq, Catastrophic.wp_bind, Heap.wp_alloc]
    refine iff_of_true ?_ Catastrophic.wp_bot
    intro a _
    have hit : (Heap.empty.put a (some v)).get a = some v := Heap.get_put ..
    have ne : Heap.empty.put a (some v) ≠ Heap.empty := fun e => by rw [e] at hit; cases hit
    rw [dagger_fix]
    simp [emptyTest, memory, seq, Ghost.guard, ne]
  · rw [parameterized, dagger_fix]
    simp [emptyTest, promoted, seq, Ghost.guard, ret]

end Silmaril.Proofs.SSA.AssertionIdeas.Promotion
