module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.TLC.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Functions.Thms

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged.TLCProofs

open Graph

universe u

variable {g h k : Graph.{u}} {x : Value.{u}}

theorem lookup_overlay (g h : Graph.{u}) (x : Value.{u}) :
    (overlay g h).lookup x = (g.lookup x).or (h.lookup x) := by
  cases hg : g.lookup x with
  | some y =>
    have hm : (g.domain.union h.domain).mem x :=
      SetData.mem_union.mpr (.inl (mem_domain.mpr ⟨y, lookup_eq_some.mp hg⟩))
    simp [overlay, lookup_ofFn hm, hg]
  | none =>
    cases hh : h.lookup x with
    | some y =>
      have hm : (g.domain.union h.domain).mem x :=
        SetData.mem_union.mpr (.inr (mem_domain.mpr ⟨y, lookup_eq_some.mp hh⟩))
      simp [overlay, lookup_ofFn hm, hg, hh]
    | none =>
      apply lookup_eq_none.mpr
      simp only [overlay, domain_ofFn, SetData.mem_union, not_or]
      exact ⟨lookup_eq_none.mp hg, lookup_eq_none.mp hh⟩

theorem relates_overlay {y : Value.{u}} :
    (overlay g h).relates x y ↔ g.relates x y ∨ (¬ g.domain.mem x ∧ h.relates x y) := by
  rw [← lookup_eq_some, lookup_overlay]
  by_cases hx : g.domain.mem x
  · obtain ⟨z, hz⟩ := mem_domain.mp hx
    simp [lookup_eq_some.mpr hz, ← lookup_eq_some, hx]
  · simp only [lookup_eq_none.mpr hx, Option.none_or, lookup_eq_some, hx, not_false_eq_true,
      true_and, iff_or_self]
    exact fun hr => absurd (mem_domain.mpr ⟨y, hr⟩) hx

theorem lookup_eq_none_of_domain_empty (hg : g.domain = SetData.empty) (x : Value.{u}) :
    g.lookup x = none := by
  apply lookup_eq_none.mpr
  rw [hg]
  simp [SetData.empty, SetData.mem, ZFSet.notMem_empty]

theorem overlay_of_subset (hs : ∀ x, h.domain.mem x → g.domain.mem x) : overlay g h = g := by
  refine Graph.ext fun x => ?_
  rw [lookup_overlay]
  cases hg : g.lookup x with
  | some y => rfl
  | none =>
    have hx := lookup_eq_none.mp hg
    simpa using lookup_eq_none.mpr (fun m => hx (hs x m))

theorem overlay_comm_of_disjoint (hd : ∀ x, g.domain.mem x → ¬ h.domain.mem x) :
    overlay g h = overlay h g := by
  refine Graph.ext fun x => ?_
  rw [lookup_overlay, lookup_overlay]
  cases hg : g.lookup x with
  | none => simp
  | some y =>
    have hx := hd x (mem_domain.mpr ⟨y, lookup_eq_some.mp hg⟩)
    simp [lookup_eq_none.mpr hx]

open Classical in
theorem lookup_singleton (d e x : Value.{u}) :
    (Graph.singleton d e).lookup x = if x = d then some e else none := by
  by_cases hx : x = d
  · subst hx
    simp [Graph.singleton, lookup_ofFn (show (SetData.enum [x]).mem x by simp)]
  · simp only [hx, ite_false]
    exact lookup_eq_none.mpr (by simpa [Graph.singleton] using hx)

open Classical in
theorem overlay_reference (unspecified : Unspecified.{u}) (g h : Graph.{u}) :
    overlay g h = ofFn (g.domain.union h.domain) fun x =>
      if g.domain.mem x then Value.apply unspecified (.function g) x
      else Value.apply unspecified (.function h) x := by
  refine Graph.ext fun x => ?_
  by_cases hm : (g.domain.union h.domain).mem x
  · rw [lookup_overlay, lookup_ofFn hm]
    by_cases hx : g.domain.mem x
    · obtain ⟨y, hy⟩ := mem_domain.mp hx
      simp [hx, lookup_eq_some.mpr hy, Value.apply_function _ hy]
    · obtain ⟨y, hy⟩ := mem_domain.mp ((SetData.mem_union.mp hm).resolve_left hx)
      simp [hx, lookup_eq_none.mpr hx, lookup_eq_some.mpr hy, Value.apply_function _ hy]
  · rw [lookup_eq_none.mpr (by simpa [overlay] using hm), lookup_eq_none.mpr (by simpa using hm)]

end Silmaril.Logic.Temporal.TLA.Data.Tagged.TLCProofs
