module

public import Silmaril.Proofs.SSA.EntryRetractions.Frames

/-! A receiver supported by the environment cannot distinguish an inaccessible part of its
heap from a remote copy supplied by the caller. -/

public section
namespace SSA.EntryRetractions.Proofs
open Nom Ref SSA.Std SepAlg Machine

variable {N X Y : Type} [DecidableEq N] [Infinite N] [Nominal N X] [Nominal N Y]
    {x : X} {G : Finset N} {q : Heap N}

/-- Fix the environment while moving a heap away from both finite runs.
The keys of the heap avoid G. Its stored pointers may refer to G. -/
theorem separate (hx : ¬ supp (𝔸 := N) x ⊆ G) (hq : Disjoint q.dom G)
    (D B : Finset N) (db : Disjoint B G) :
    ∃ π : FinPerm N, (∀ a ∈ G, π a = a) ∧ π • x ≠ x ∧
      (Disjoint D (π • q).dom ∧ Disjoint B (supp (π • q))) ∧
      (Disjoint D (π⁻¹ • q).dom ∧ Disjoint B (supp (π⁻¹ • q))) := by
  let F := (D ∪ B) ∪ (supp (𝔸 := N) x ∪ supp q)
  have hd : D ⊆ F := Finset.subset_union_left.trans Finset.subset_union_left
  have hb : B ⊆ F := Finset.subset_union_right.trans Finset.subset_union_left
  have sx : supp (𝔸 := N) x ⊆ F := Finset.subset_union_left.trans Finset.subset_union_right
  have sq : supp (𝔸 := N) q ⊆ F := Finset.subset_union_right.trans Finset.subset_union_right
  obtain ⟨π, fix, apart⟩ := exists_fresh_perm (F \ G) G F Finset.sdiff_disjoint
  have both (a : N) (ha : a ∈ F) (pa : π a ∈ F) : a ∈ G ∧ π a ∈ G := by
    have hg : a ∈ G := by
      by_contra ng
      exact Finset.disjoint_left.mp apart (Finset.mem_map.mpr ⟨a, Finset.mem_sdiff.mpr ⟨ha, ng⟩, rfl⟩) pa
    exact ⟨hg, by rw [fix a hg]; exact hg⟩
  have check (ρ : FinPerm N) (b : ∀ a ∈ F, ρ a ∈ F → a ∈ G ∧ ρ a ∈ G) :
      Disjoint D (ρ • q).dom ∧ Disjoint B (supp (ρ • q)) := by
    rw [Heap.smul_dom, ← map_supp]
    constructor
    · refine Finset.disjoint_left.mpr ?_
      intro a ha hm
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hm
      exact Finset.disjoint_left.mp hq hc (b c (sq (Heap.dom_subset_supp q hc)) (hd ha)).1
    · refine Finset.disjoint_left.mpr ?_
      intro a ha hm
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hm
      exact Finset.disjoint_left.mp db ha (b c (sq hc) (hb ha)).2
  refine ⟨π, fix, ?_, check π both, check π⁻¹ ?_⟩
  · intro heq; apply hx
    intro a ha
    apply (both a (sx ha) ?_).1
    apply sx
    rw [← heq, ← map_supp]
    exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
  · intro a ha pa
    simpa using (both _ pa (by simpa using ha)).symm

omit [Infinite N] in
private theorem overlap {z v r : Heap N} (π : FinPerm N)
    (fixed : π • r = r) (j : Join q r v) (k : Join v (π • q) z) :
    Join (π • v) q z := by
  obtain ⟨_, a, b⟩ := join_assoc j k
  have h := NomSepAlg.join_smul π j
  rw [fixed] at h
  rw [join_func a (join_comm h)] at b
  exact join_comm b

/-- In a successful identity round trip, suppose the intermediate heap
consists of an environment-supported part and a part with no ambient keys.
Then a hidden input name entails a hidden name in the intermediate value.
No type, mode or syntactic restriction is needed here. -/
theorem payload_support {w v r : Heap N} {y : Y} {B E : Finset N}
    {send : (model N).T Y} {recv : Y → (model N).T X}
    (hx : ¬ supp (𝔸 := N) x ⊆ G) (scope : FunSupports (↑G : Set N) recv)
    (fold : ∀ f u, Join w f u → (model N).M.out (Tree.bind send recv) u =
      (model N).M.out (Tree.ret x) u)
    (a : (model N).M.Exits send w B y v) (b : (model N).M.Exits (recv y) v E x w)
    (db : Disjoint (B ∪ E) G) (j : Join q r v) (hq : Disjoint q.dom G) (hr : supp (𝔸 := N) r ⊆ G) :
    ¬ supp (𝔸 := N) y ⊆ G := by
  intro hy
  have em : (model N).M.Equivariant := withGhost_equivariant Std.equivariant
  obtain ⟨H, A⟩ := frame_run a
  obtain ⟨K, C⟩ := frame_run b
  obtain ⟨π, fix, ne, ⟨d, t⟩, ⟨d', t'⟩⟩ := separate hx hq (H ∪ K ∪ w.dom ∪ v.dom) (B ∪ E) db
  simp only [Finset.disjoint_union_left] at d d' t t'
  have jw := Heap.join_iff.mpr ⟨d.1.2, rfl⟩
  have jv := Heap.join_iff.mpr ⟨d.2, rfl⟩
  have iw := Heap.join_iff.mpr ⟨d'.1.2, rfl⟩
  have iv := Heap.join_iff.mpr ⟨d'.2, rfl⟩
  have a' := A _ _ _ d.1.1.1 t.1 jw jv
  have b' := C _ _ _ d'.1.1.2 t'.2 iv iw
  have last := b'.smul em π
  have k := NomSepAlg.join_smul π iv
  rw [smul_inv_smul] at k
  have kr := overlap π (smul_eq_of_fixes_supp (fun i hi => fix _ (hr hi))) j jv
  have fixed : π • recv y = recv y := by
    apply (scope.apply y) π
    intro i hi
    exact fix i ((Finset.mem_union.mp hi).elim id (fun hi => hy hi))
  rw [fixed, join_func k kr] at last
  have crossed := Exits.bind scope a' (db.mono_left Finset.subset_union_left) last
  have same := (fold _ _ jw).symm
  have obs := (Machine.out_eq_iff.mp same).2 (model N).M.not_faults_ret
  obtain ⟨_, _, _, e, out⟩ := (obs.1 _).mpr ⟨_, _, _, crossed, rfl⟩
  rw [Machine.exits_ret_iff] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ne (Prod.mk.inj (Res.eq_of_mk_eq_mk_empty out).1).1

end SSA.EntryRetractions.Proofs
