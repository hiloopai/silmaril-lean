module

public import Silmaril.SSA.HeapLocal.Strength.Defs

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X Y : Obj A} {b : Bool}

theorem fresh_sep {g : Heap A} {c : T b Y} {B : Finset A} {y : Y}
    (h : Disjoint g.dom c.heap.dom) (he : c.run = Out.ok B y) (hf : Disjoint B g.dom) :
    Disjoint g.dom (Y.fp y).dom := by
  have hy := success_iff.mp (he ▸ c.valid)
  exact Finset.disjoint_left.mpr fun a ha hay => Finset.disjoint_left.mp h ha
    (hy (Finset.mem_sdiff.mpr ⟨hay, Finset.disjoint_left.mp hf.symm ha⟩))

private theorem attach_smul (π : FinPerm A) (x : X) (y : Y) :
    π • attach x y = attach (π • x) (π • y) := by
  have hd : Disjoint (X.fp (π • x)).dom (Y.fp (π • y)).dom ↔
      Disjoint (X.fp x).dom (Y.fp y).dom := by simp
  by_cases h : Disjoint (X.fp x).dom (Y.fp y).dom
  · simp only [attach, dite_eq_left h, dite_eq_left (hd.mpr h), Out.smul_ok, Finset.map_empty]
    exact congrArg _ (Split.Pair.ext rfl rfl)
  · simp only [attach, dite_eq_right h, dite_eq_right (mt hd.mp h), Out.smul_fail]

private theorem attach_supp (x : X) :
    FunSupports (↑(supp (𝔸 := A) x) : Set A) (attach (Y := Y) x) :=
  fun π h y => (attach_smul π x y).trans (congrArg (fun a => attach a (π • y)) (supp_supports x π h))

theorem carry_smul (π : FinPerm A) (p : tensor X (T b Y)) : carry (π • p) = π • carry p := by
  exact (Out.bind_smul ⟨_, attach_supp p.fst⟩ ⟨_, attach_supp (π • p.fst)⟩ π
    (attach_smul π p.fst) p.snd.run).symm

theorem carry_ok (p : tensor X (T b Y)) {B : Finset A} {y : Y}
    (e : p.snd.run = Out.ok B y) (h : Disjoint B (supp (𝔸 := A) p.fst))
    (hd : Disjoint (X.fp p.fst).dom (Y.fp y).dom) :
    carry p = Out.ok B (pair p.fst y hd) := by
  rw [carry, e, Out.bind_ok (attach_supp p.fst) h, attach, dite_eq_left hd, Out.hide_ok,
    Finset.union_empty]

theorem carry_valid (p : tensor X (T b Y)) : Outcome b (tensor X Y) p.fp (carry p) := by
  rcases Out.fresh p.snd.run (supp (𝔸 := A) p.fst) with e | ⟨B, y, e, h⟩
  · rw [carry, e, Out.fail_bind]
    exact .failure (failure_iff.mp (e ▸ p.snd.valid))
  · have hd := fresh_sep p.join.1 e (h.mono_right (dom_support X p.fst))
    rw [carry_ok p e h hd]
    apply Outcome.success
    rw [Heap.join_dom p.join]
    intro a ha
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_union.mp ha with hx | hy
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (success_iff.mp (e ▸ p.snd.valid) (Finset.mem_sdiff.mpr ⟨hy, hn⟩))

end Silmaril.SSA.HeapLocal.Proofs
