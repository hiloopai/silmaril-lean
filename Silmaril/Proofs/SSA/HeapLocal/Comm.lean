module

public import Silmaril.SSA.HeapLocal.Comm.Defs

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X Y : Obj A} {b : Bool}

theorem local_support (c : T b X) :
    supp (𝔸 := A) c = supp c.heap ∪ supp c.run := by
  apply Finset.Subset.antisymm
  · apply supp_subset
    intro π h
    exact Local.ext (supp_supports _ π fun a ha => h a (Finset.mem_union_left _ ha))
      (supp_supports _ π fun a ha => h a (Finset.mem_union_right _ ha))
  · exact Finset.union_subset (supp_map_subset Local.heap (fun _ _ => rfl) c)
      (supp_map_subset Local.run (fun _ _ => rfl) c)

theorem apart_runs (a : T b X) (c : T b Y) (s : Finset A) :
    a.run = Out.fail ∨ c.run = Out.fail ∨
    ∃ B x D y, a.run = Out.ok B x ∧ c.run = Out.ok D y ∧
      Disjoint B (supp y) ∧ Disjoint D (supp x) ∧
      Disjoint B (supp c.heap) ∧ Disjoint D (supp a.heap) ∧ Disjoint B s ∧ Disjoint D s := by
  rcases a.run with o | ⟨⟩
  swap; · exact .inl rfl
  rcases c.run with p | ⟨⟩
  swap; · exact .inr (.inl rfl)
  obtain ⟨B, x, D, y, rfl, rfl, _, _, hb, hd⟩ := apart o p (s ∪ supp a.heap ∪ supp c.heap)
  simp only [Finset.disjoint_union_right] at hb hd
  exact .inr (.inr ⟨B, x, D, y, rfl, rfl, hb.2, hd.2, hb.1.2, hd.1.1.2, hb.1.1.1, hd.1.1.1⟩)

private theorem avoids {a : T b X} {B D : Finset A} {x : X} (e : a.run = Out.ok B x)
    (h : Disjoint D (supp a.heap)) (hx : Disjoint D (supp x)) : Disjoint D (supp a) := by
  rw [local_support, e, Out.ok, Seg.supp_inl, Res.supp_mk, Finset.disjoint_union_right]
  exact ⟨h, hx.mono_right Finset.sdiff_subset⟩

/-- Both composites give the stated joint restriction, for every such pair of representatives. -/
theorem parallel_ok (p : tensor (T b X) (T b Y)) {B D : Finset A} {x : X} {y : Y}
    (ex : p.fst.run = Out.ok B x) (ey : p.snd.run = Out.ok D y)
    (hb : Disjoint B (supp y)) (hd : Disjoint D (supp x))
    (hB : Disjoint B (supp p.snd.heap)) (hD : Disjoint D (supp p.fst.heap)) :
    ∃ h : Disjoint (X.fp x).dom (Y.fp y).dom,
      (parallel b X Y p).run = Out.ok (B ∪ D) (pair x y h) ∧
      (reverse b X Y p).run = Out.ok (B ∪ D) (pair x y h) := by
  have h₁ := (fresh_sep p.join.1.symm ex (hB.mono_right (Heap.dom_subset_supp _))).symm
  have h₂ := fresh_sep p.join.1 ey (hD.mono_right (Heap.dom_subset_supp _))
  refine ⟨fresh_sep h₁ ey (hd.mono_right (dom_support X x)), ?_, ?_⟩
  · have e := extend_ok (strength b X Y) (costrength_ok p ex (avoids ey hB hb))
    exact e.trans (congrArg (Out.hide B) (strength_ok (pair x p.snd h₁) ey hd))
  · rw [Finset.union_comm]
    have e := extend_ok (costrength b X Y) (strength_ok p ey (avoids ex hD hd))
    exact e.trans (congrArg (Out.hide D) (costrength_ok (pair p.fst y h₂) ex hb))

/-- Either undefined input makes both orders undefined. -/
theorem parallel_fail (p : tensor (T b X) (T b Y)) (e : p.fst.run = Out.fail ∨ p.snd.run = Out.fail) :
    (parallel b X Y p).run = Out.fail ∧ (reverse b X Y p).run = Out.fail := by
  rcases e with e | e
  · refine ⟨extend_fail _ (costrength_fail p e), ?_⟩
    rcases Out.fresh p.snd.run (supp p.fst) with h | ⟨D, y, h, hd⟩
    · exact extend_fail _ (strength_fail p h)
    · refine (extend_ok (costrength b X Y) (strength_ok p h hd)).trans ?_
      exact congrArg (Out.hide D) (costrength_fail (pair p.fst y _) e)
  · refine ⟨?_, extend_fail _ (strength_fail p e)⟩
    rcases Out.fresh p.fst.run (supp p.snd) with h | ⟨B, x, h, hb⟩
    · exact extend_fail _ (costrength_fail p h)
    · refine (extend_ok (strength b X Y) (costrength_ok p h hb)).trans ?_
      exact congrArg (Out.hide B) (strength_fail (pair x p.snd _) e)

theorem commutative (b : Bool) (X Y : Obj A) : parallel b X Y = reverse b X Y := by
  refine Hom.ext fun p => Local.ext rfl ?_
  rcases apart_runs p.fst p.snd ∅ with e | e | ⟨B, x, D, y, ex, ey, hb, hd, hB, hD, _⟩
  · obtain ⟨l, r⟩ := parallel_fail p (.inl e); exact l.trans r.symm
  · obtain ⟨l, r⟩ := parallel_fail p (.inr e); exact l.trans r.symm
  · obtain ⟨_, l, r⟩ := parallel_ok p ex ey hb hd hB hD
    exact l.trans r.symm

theorem symmetric (b : Bool) (X Y : Obj A) :
    (parallel b X Y).comp (map b (swap X Y)) =
      (swap (T b X) (T b Y)).comp (parallel b Y X) := by
  refine Hom.ext fun p => Local.ext rfl ?_
  let q := swap (T b X) (T b Y) p
  rcases apart_runs p.fst p.snd ∅ with e | e | ⟨B, x, D, y, ex, ey, hb, hd, hB, hD, _⟩
  · exact (map_fail _ (parallel_fail p (.inl e)).1).trans (parallel_fail q (.inr e)).1.symm
  · exact (map_fail _ (parallel_fail p (.inr e)).1).trans (parallel_fail q (.inl e)).1.symm
  · obtain ⟨_, l, _⟩ := parallel_ok p ex ey hb hd hB hD
    obtain ⟨_, r, _⟩ := parallel_ok q ey ex hd hb hD hB
    refine (map_ok (swap X Y) l).trans (Eq.trans ?_ r.symm)
    rw [Finset.union_comm B D]
    exact congrArg _ (Split.Pair.ext rfl rfl)

end Silmaril.SSA.HeapLocal.Proofs
