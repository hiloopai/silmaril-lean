module

public import Silmaril.Numeric.EFT.Add.Defs
import Silmaril.Proofs.Numeric.EFT.Add.Grid
import Silmaril.Proofs.Numeric.EFT.Add.Packed
import Mathlib.Tactic.Ring

/-! Identify the actual rounded words in each operation of the two algorithms. -/

public section

namespace Silmaril.Proofs.Numeric.EFT.Add

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Std Silmaril.Numeric.EFT.Add

variable {F : Interchange} {a b : Binary F} {x y s v : ℚ}

theorem fastTwoSum_exact (ha : value? a = some x) (hb : value? b = some y)
    (ho : |y| ≤ |x|) (hs : value? (a + b) = some s) :
    value? (fastTwoSum a b).lo = some (x + y - s) := by
  obtain ⟨rx, mx⟩ := value_spec ha
  obtain ⟨ry, my⟩ := value_spec hb
  have rs := (add_spec ha hb).1 s hs
  obtain ⟨rv, mv⟩ := recover rx ry rs ho
  have hv := sub_exact hs ha rv (mv.trans mx)
  obtain ⟨re, me⟩ := residual rx ry rs
  have he : x + y - s = y - (s - x) := by ring
  rw [he] at re me ⊢
  exact sub_exact hb hv re (me.trans my)

/-- If the virtual addend v is inexact, y must dominate x and the high
sum cannot have cancelled down to x. Recover in the order s, -x. -/
private theorem inexact_virtual (ha : value? a = some x) (hb : value? b = some y)
    (hs : value? (a + b) = some s) (hv : value? (a + b - a) = some v) (hne : v ≠ s - x) :
    let V := a + b - a
    value? (a - (a + b - V)) = some (x - (s - v)) ∧ value? (b - V) = some (y - v) := by
  obtain ⟨rx, mx⟩ := value_spec ha
  obtain ⟨ry, my⟩ := value_spec hb
  obtain ⟨rs, ms⟩ := value_spec hs
  have rnd := (add_spec ha hb).1 s hs
  have rv := (sub_spec hs ha).1 v hv
  have ho : |x| ≤ |y| := by
    by_contra! h
    exact hne (fixed rv (recover rx ry rnd h.le).1)
  have hx : |x| ≤ |s| := by
    apply lower rnd rx
    by_contra! h
    have hsum := fixed rnd (cancel_rep rx ry h.le (h.le.trans ho))
    exact hne (fixed rv (by simpa [hsum] using ry))
  obtain ⟨rd, md⟩ := virtual_sub rx ry rnd rv ho
  have rn : F.fmt.grid.Rep |-x| := by simpa using rx
  rw [sub_eq_add_neg] at rv
  obtain ⟨ru, mu⟩ := recover rs rn rv (by simpa using hx)
  rw [abs_sub_comm] at ru mu
  have hu := sub_exact hs hv ru (mu.trans ms)
  obtain ⟨re, me⟩ := residual rs rn rv
  have he : s + -x - v = -(x - (s - v)) := by ring
  simp only [he, abs_neg] at re me
  exact ⟨sub_exact ha hu re (me.trans mx), sub_exact hb hv rd (md.trans my)⟩

theorem twoSum_exact (ha : value? a = some x) (hb : value? b = some y)
    (hs : value? (a + b) = some s) (hv : value? (a + b - a) = some v) :
    value? (twoSum a b).lo = some (x + y - s) := by
  obtain ⟨rx, mx⟩ := value_spec ha
  obtain ⟨ry, my⟩ := value_spec hb
  obtain ⟨re, me⟩ := residual rx ry ((add_spec ha hb).1 s hs)
  have hm := me.trans my
  let V := a + b - a
  have hd : value? (a - (a + b - V)) = some (x - (s - v)) ∧
      value? (b - V) = some (y - v) := by
    by_cases he : v = s - x
    · have hu : s - v = x := by rw [he]; ring
      have hb' : y - v = x + y - s := by rw [he]; ring
      have hv' := sub_exact hs hv (by rwa [hu]) (by rwa [hu])
      refine ⟨sub_exact ha hv' ?_ ?_, sub_exact hb hv (by rwa [hb']) (by rwa [hb'])⟩
      · rw [hu, sub_self, abs_zero]
        exact F.fmt.grid.rep_zero
      · rw [hu, sub_self, abs_zero]
        exact (abs_nonneg x).trans mx
    · exact inexact_virtual ha hb hs hv he
  have he : x + y - s = (x - (s - v)) + (y - v) := by ring
  rw [he] at re hm ⊢
  exact add_exact hd.1 hd.2 re hm

theorem twoSum_of_le (ha : value? a = some x) (hb : value? b = some y)
    (hm : |x| + |y| ≤ F.fmt.maxFinite) : (twoSum a b).Exact (x + y) := by
  obtain ⟨s, hs⟩ := (add_spec ha hb).2 ((abs_add_le x y).trans hm)
  have hr := (add_spec ha hb).1 s hs
  have he : |s - (x + y)| ≤ |x| := by
    rw [abs_sub_comm]
    simpa using near hr (value_spec hb).1
  have hvle : |s - x| ≤ F.fmt.maxFinite := calc
    _ = |s - (x + y) + y| := by congr 1; ring
    _ ≤ |s - (x + y)| + |y| := abs_add_le _ _
    _ ≤ _ := (add_le_add_left he _).trans hm
  obtain ⟨v, hv⟩ := (sub_spec hs ha).2 hvle
  exact ⟨s, hs, hr, twoSum_exact ha hb hs hv⟩

end Silmaril.Proofs.Numeric.EFT.Add
