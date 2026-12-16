module

public import Silmaril.SSA.HeapLocal.Frame.Defs

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice SepAlg
variable {A : Type} [DecidableEq A] [Infinite A] {X Y : Obj A} {b : Bool}

theorem unframe (X : Obj A) (o : Out A X) (g : Heap A) :
    Out.bind (frame X o g) (fun p => Out.ok ∅ p.snd) = o := by
  rcases Out.fresh o (supp g) with rfl | ⟨B, x, rfl, hb⟩
  · rfl
  · rw [frame_ok x g hb, Out.equivariant_bind_ok (by simp), Out.hide_ok, Finset.union_empty]

theorem realises_unique {c : Global A X} {a d : T b X}
    (h : a.heap = d.heap) (ha : Realises c a) (hd : Realises c d) : a = d := by
  refine Local.ext h ?_
  rw [← unframe X a.run emp, ← unframe X d.run emp,
      ← ha emp (join_emp a.heap).1, ← hd emp (join_emp d.heap).1, h]

theorem onExtensions_join (a : T b X) {g w : Heap A} (h : Join a.heap g w) :
    onExtensions a w = frame X a.run g := by
  have e : ∃ g, Join a.heap g w := ⟨g, h⟩
  rw [onExtensions, dite_eq_left e, join_cancel (join_comm e.choose_spec) (join_comm h)]

theorem onExtensions_smul (π : FinPerm A) (a : T b X) (w : Heap A) :
    π • onExtensions a w = onExtensions (π • a) (π • w) := by
  by_cases h : ∃ g, Join a.heap g w
  · obtain ⟨g, hg⟩ := h
    rw [onExtensions_join a hg, onExtensions_join (π • a) (NomSepAlg.join_smul π hg), frame_smul]
    rfl
  · have hn : ¬ ∃ g, Join (π • a).heap g (π • w) := by
      rintro ⟨g, hg⟩
      change Join (π • a.heap) g (π • w) at hg
      exact h ⟨π⁻¹ • g, by simpa using NomSepAlg.join_smul π⁻¹ hg⟩
    rw [onExtensions, onExtensions, dite_eq_right h, dite_eq_right hn, Out.smul_fail]

/-- A single finitely supported continuation may consult both the value and the new heap.
It must realise the given local arrow at each returned value. -/
theorem realises_extend {a : T b X} {c : Global A X} {k : StateK A X Y} {f : Hom X (T b Y)}
    (hc : Realises c a) (hk : ∀ x, Realises (k.at x) (f x)) :
    Realises (c.bind k) (extend f a) := by
  intro g hg
  change Disjoint a.heap.dom g.dom at hg
  change Out.bind (c.val (a.heap.union g)) k.val = _
  rw [hc g hg]
  obtain ⟨s, hs⟩ := k.property
  rcases Out.fresh a.run (s ∪ supp g) with e | ⟨B, x, e, hb⟩
  · rw [extend_fail f e, e, frame_fail, Out.fail_bind, frame_fail]
  · obtain ⟨hk', hg'⟩ := Finset.disjoint_union_right.mp hb
    have hh : (f x).heap = X.fp x := f.map_fp x
    have hy := (fresh_sep hg.symm e (hg'.mono_right (Heap.dom_subset_supp _))).symm
    rw [extend_ok f e, e, frame_ok x g hg', Out.bind_ok hs hk', frame_hide _ g hg']
    have h := hk x g (hh.symm ▸ hy)
    rw [hh] at h
    exact congrArg (Out.hide B) h

theorem canonical_bind (a : T b X) {k : StateK A X Y} {f : Hom X (T b Y)}
    (hk : ∀ x, Realises (k.at x) (f x)) (w : Heap A) :
    Out.bind (onExtensions a w) k.val = onExtensions (extend f a) w := by
  by_cases h : ∃ g, Join a.heap g w
  · obtain ⟨g, hd, rfl⟩ := h
    let c : Global A X :=
      ⟨onExtensions a, ⟨supp a, fun π e v => by rw [onExtensions_smul, supp_supports a π e]⟩⟩
    have hc : Realises c a := fun _ e => onExtensions_join a ⟨e, rfl⟩
    exact (realises_extend hc hk g hd).trans (onExtensions_join (extend f a) ⟨hd, rfl⟩).symm
  · have hn : ¬ ∃ g, Join (extend f a).heap g w := h
    rw [onExtensions, onExtensions, dite_eq_right h, dite_eq_right hn, Out.fail_bind]

end Silmaril.SSA.HeapLocal.Proofs
