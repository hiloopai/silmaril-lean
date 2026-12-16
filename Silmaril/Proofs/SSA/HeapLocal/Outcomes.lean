module

public import Silmaril.SSA.HeapLocal.Outcomes.Defs

public section

namespace Silmaril.SSA.HeapLocal.Proofs

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X Y : Obj A} {b : Bool}
  {B D : Finset A} {x y : X} {h : Heap A} {o : Out A X}

private theorem domain_subset (e : Res.mk B x = Res.mk D y) :
    (X.fp x).dom \ B ⊆ (X.fp y).dom \ D := by
  obtain ⟨π, he, hf⟩ := Res.mk_eq_mk.mp e
  intro a ha
  obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨fix, names⟩ := hf a (dom_support X x ha)
  rw [fix hn] at names
  apply Finset.mem_sdiff.mpr
  refine ⟨?_, fun hz => hn (names.mpr hz)⟩
  have hy := (SSA.smul_mem_dom (π := π)).mpr ha
  rw [fix hn, ← X.fp_smul, show π • x = y from he] at hy
  exact hy

theorem domain_eq (e : Res.mk B x = Res.mk D y) :
    (X.fp x).dom \ B = (X.fp y).dom \ D := by
  exact Finset.Subset.antisymm (domain_subset e) (domain_subset e.symm)

theorem success_iff : Outcome b X h (Out.ok B x) ↔ (X.fp x).dom \ B ⊆ h.dom := by
  refine ⟨?_, .success B x⟩
  generalize eq : Out.ok B x = q
  intro hq
  cases hq with
  | failure => cases eq
  | success C z hz => exact (domain_subset (Sum.inl.inj eq)).trans hz

theorem failure_iff : Outcome b X h Out.fail ↔ b = true := by
  refine ⟨?_, .failure⟩
  generalize eq : (Out.fail : Out A X) = q
  intro hq
  cases hq with
  | failure hb => exact hb
  | success => cases eq

theorem outcome_smul (π : FinPerm A) (ho : Outcome b X h o) :
    Outcome b X (π • h) (π • o) := by
  cases ho with
  | failure hb => exact .failure hb
  | success B x hx =>
    rw [Out.smul_ok]
    apply Outcome.success
    rw [X.fp_smul]
    intro a ha
    obtain ⟨l, rfl⟩ := π.toPerm.surjective a
    obtain ⟨hl, hn⟩ := Finset.mem_sdiff.mp ha
    exact SSA.smul_mem_dom.mpr (hx (Finset.mem_sdiff.mpr
      ⟨SSA.smul_mem_dom.mp hl, fun hm => hn (Finset.mem_map.mpr ⟨l, hm, rfl⟩)⟩))

theorem outcome_bind (ho : Outcome b X h o) {f : X → Out A Y}
    (he : ∀ (π : FinPerm A) x, π • f x = f (π • x))
    (hf : ∀ x, Outcome b Y (X.fp x) (f x)) : Outcome b Y h (Out.bind o f) := by
  cases ho with
  | failure hb => exact .failure hb
  | success B x hx =>
    rw [Out.equivariant_bind_ok he]
    generalize eq : f x = z
    have hz := eq ▸ hf x
    cases hz with
    | failure hb => exact .failure hb
    | success C y hy =>
      rw [Out.hide_ok]
      apply Outcome.success
      intro a ha
      obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp ha
      exact hx (Finset.mem_sdiff.mpr
        ⟨hy (Finset.mem_sdiff.mpr ⟨ha, fun z => hn (Finset.mem_union_right _ z)⟩),
          fun z => hn (Finset.mem_union_left _ z)⟩)

end Silmaril.SSA.HeapLocal.Proofs
