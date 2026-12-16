module

public import Silmaril.SSA.AssertionIdeas.Examples.Defs

/-! # Forward a read through a local call and eliminate a loop-carried cell -/

public section
namespace Silmaril.Proofs.SSA.AssertionIdeas.Examples

open Silmaril.SSA.AssertionIdeas Silmaril.SSA.AssertionIdeas.Examples
open Silmaril.SSA.AssertionPowerset _root_.SSA.SepAlg

variable {L V Y : Type} [DecidableEq L] {f : Beh (Heap L V) Y}
  {P : Set (Heap L V)} {Q : Post (Heap L V) Y}

private theorem swap {H : Type} [_root_.SSA.SepAlg H] (A B C : Set H) :
    star A (star B C) ⊆ star B (star A C) := by
  rintro w ⟨a, bc, ha, ⟨b, c, hb, hc, j⟩, k⟩
  obtain ⟨ab, l, r⟩ := join_assoc' k j
  obtain ⟨ac, m, n⟩ := join_assoc (join_comm l) r
  exact ⟨b, ac, hb, ⟨a, c, ha, hc, m⟩, n⟩

/-- Neel Krishnaswami's §5.10. No strict locality, independence or
termination of the abstract instruction is required. -/
theorem worked (l : L) (zero : V) (isz : V → Bool) (hz : isz zero = true)
    (loc : Local f) (ok : P ⊆ raw f Q) (F : Set (Heap L V)) :
    Equation (pre l P F) (tested l zero f isz) (forwarded l zero f) (exits l zero Q F) := by
  let cell : Set (Heap L V) := {Heap.cell l zero}
  let after := fun y => star cell (star (Q y) F)
  have tf : Triple P f Q := by rw [Triple, ← (local_iff f).mp loc]; exact ok
  have step : Triple (star cell (star P F)) f after :=
    triple_mono (triple_frame tf (star cell F)) (swap ..) (fun _ => swap ..)
  let store := triple_frame (Heap.op_valid (Heap.Op.write l zero)) (star P F)
  unfold tested forwarded
  refine (unframe ⟨store, store, fun _ _ _ _ _ => rfl⟩).seq fun _ => ?_
  refine (unframe ⟨step, step, fun _ _ _ _ _ => rfl⟩).seq fun y => ?_
  have eq : Set.EqOn (seq (Heap.read l) fun v => ret (if isz v then Sum.inl y else Sum.inr y))
      (ret (Sum.inl y)) (after y) := by
    rintro w ⟨a, g, hc, _, j⟩
    have hit := Ghost.contents.mp ⟨a, g, hc, Set.mem_univ _, j⟩
    rw [Heap.read_known hit, hz]
    rfl
  have right : after y ⊆ raw (ret (.inl y)) (exits l zero Q F) := by rw [raw_ret]; rfl
  exact ⟨fun _ m => by simpa only [raw, Set.mem_ofPred_eq, eq m] using right m, right, eq⟩

/-- The block bound to the second exit is immaterial. -/
theorem thread_jump {Z : Type} (l : L) (zero : V) (isz : V → Bool) (hz : isz zero = true)
    (loc : Local f) (ok : P ⊆ raw f Q) (F : Set (Heap L V))
    (left right other : Y → Beh (Heap L V) Z) {R : Post (Heap L V) Z}
    (ht : ∀ y, exits l zero Q F (.inl y) ⊆ raw (left y) R) :
    Equation (pre l P F) (seq (tested l zero f isz) (Sum.elim left right))
      (seq (forwarded l zero f) (Sum.elim left other)) R := by
  apply (worked l zero isz hz loc ok F).seq
  rintro (y | y)
  · exact ⟨ht y, ht y, fun _ _ => rfl⟩
  · exact ⟨Set.empty_subset _, Set.empty_subset _, fun _ m => m.elim⟩

private theorem count_target (n w : Nat) : Promotion.parameterized count (n, w) = ret (w + n) := by
  induction n generalizing w with
  | zero =>
    rw [Promotion.parameterized, dagger_fix]
    simp [count, Promotion.promoted, ret_seq]
  | succ n ih =>
    rw [Promotion.parameterized, dagger_fix]
    simp only [count, Promotion.promoted, ret_seq, Sum.elim_inr]
    change Promotion.parameterized count (n, w + 1) = _
    rw [ih, Nat.add_right_comm, Nat.add_assoc]

/-- For every iteration count and outside heap, exactly one result
remains and the heap is unchanged. -/
theorem count_promoted (n w : Nat) : Promotion.allocated count n w = ret (w + n) := by
  have checked : ∀ x v h, h ∈ Set.univ → Promotion.Checked (fun _ => Set.univ)
      (fun _ => Set.univ) (count x) v h := by
    rintro (_ | x) v h _
    · exact .read (.exit (Set.mem_univ h))
    · exact .read (.write (.jump (Set.mem_univ h)))
  rw [← count_target]
  funext h
  exact (Promotion.promote (I := fun _ => Set.univ) checked n w).agrees (Set.mem_univ h)

end Silmaril.Proofs.SSA.AssertionIdeas.Examples
