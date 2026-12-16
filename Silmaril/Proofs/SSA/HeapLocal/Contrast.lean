module

public import Silmaril.SSA.HeapLocal.Contrast.Defs

public section

namespace Silmaril.SSA.HeapLocal.Predicate.Proofs

open _root_.SSA _root_.SSA.SepAlg
variable {A : Type} [DecidableEq A]

theorem probe_wp (l : A) : Heap.empty ∈ wp (probe l) (fun _ => {Heap.empty}) := by
  intro g w hj
  refine ⟨⟨_, rfl⟩, ?_⟩
  rintro k b e
  exact ⟨Heap.empty, rfl, (Prod.mk.inj e).1.symm ▸ hj⟩

theorem allocate_wp [Infinite A] :
    Heap.empty ∈ wp (allocate A) (fun l => {Heap.single l (.num 0)}) := by
  intro g w hj
  have e : w = g := join_func hj (join_comm (join_emp g))
  subst w
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset g.dom
  refine ⟨⟨(g.set l (.num 0), l), hl, rfl⟩, ?_⟩
  rintro k b ⟨h, e⟩
  change k = g.set b _ at e
  subst k
  exact ⟨_, rfl, join_comm (Heap.join_single h _)⟩

theorem release_wp (l : A) :
    Heap.single l (.num 0) ∈ wp (release l) (fun _ => {Heap.empty}) := by
  intro g w hj
  have h : l ∉ g.dom := Finset.disjoint_left.mp hj.1 (by simp)
  have e := join_func hj (join_comm (Heap.join_single h (.num 0)))
  subst w
  have he := Heap.erase_set h (.num 0)
  refine ⟨⟨(g, ()), by simp [Heap.set], he.symm⟩, ?_⟩
  rintro k _ ⟨_, hk⟩
  have heq : k = g := hk.trans he
  rw [heq]
  exact ⟨Heap.empty, rfl, join_comm (join_emp g)⟩

/-- The frame is intact even when a test observes the new cell. -/
theorem probe_order (l : A) :
    (Heap.single l (.num 0), (true, l)) ∈ backward (probe l) (allocate A) Heap.empty ∧
    (Heap.single l (.num 0), (true, l)) ∉ forward (probe l) (allocate A) Heap.empty := by
  rw [backward_iff, forward_iff]
  refine ⟨⟨Heap.single l (.num 0), ⟨by simp [Heap.empty], rfl⟩, by simp [probe]⟩, ?_⟩
  rintro ⟨m, hm, _⟩
  simp [probe, Heap.empty] at hm

/-- Releasing the location enables its immediate reuse. -/
theorem reuse (l : A) :
    let w := Heap.single l (.num 0)
    (w, ((), l)) ∈ forward (release l) (allocate A) w ∧
    (w, ((), l)) ∉ backward (release l) (allocate A) w := by
  dsimp only
  rw [forward_iff, backward_iff]
  refine ⟨⟨Heap.empty, ⟨by simp, ?_⟩, ⟨by simp [Heap.empty], rfl⟩⟩, ?_⟩
  · exact (Heap.erase_set (h := Heap.empty) (l := l) (by simp [Heap.empty]) (.num 0)).symm
  · rintro ⟨_, ⟨e, _⟩, _⟩
    exact e (by simp)

/-- Global state can also sequence overlapping writes. -/
theorem overwrite (l : A) :
    forward (store l 0) (store l 1) (Heap.single l (.num 0)) ≠
    backward (store l 0) (store l 1) (Heap.single l (.num 0)) := by
  let w := Heap.single l (.num 0)
  let v := w.set l (.num 0)
  let k := v.set l (.num 1)
  have h : (k, ((), ())) ∈ forward (store l 0) (store l 1) w :=
    (forward_iff _ _ _ _ _ _).mpr ⟨v, ⟨by simp [w], rfl⟩, ⟨by simp [v, Heap.set], rfl⟩⟩
  intro e
  change forward _ _ w = backward _ _ w at e
  rw [e, backward_iff] at h
  obtain ⟨m, _, _, hm⟩ := h
  have he := congrArg (fun z : Heap A => z.val l) hm
  simp [k, Heap.set] at he

end Silmaril.SSA.HeapLocal.Predicate.Proofs
