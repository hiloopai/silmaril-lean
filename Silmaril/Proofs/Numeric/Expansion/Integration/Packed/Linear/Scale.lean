module

public import Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear.Transforms
import Silmaril.Numeric.Expansion.Integration.Packed.Thms
import Silmaril.Numeric.EFT.Add.Thms

/-! Control both components of a rounded product by the input bands. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Silmaril.Numeric.Expansion.Integration.Packed Silmaril.Numeric.Expansion.Integration.Packed.Linear
open Silmaril.Numeric.Expansion.Linear (Disjoint)
open EFT.Product

variable {x a z : Binary64} {p : Pair Binary64} {xs ws : List Binary64}

private theorem bounds
    (hr : EFT.Add.Rounded Std.Interchange.binary64.fmt (ops.val x * ops.val a) (ops.val p.hi))
    (he : ops.val p.lo = ops.val x * ops.val a - ops.val p.hi)
    (hz : z = p.hi ∨ z = p.lo) (hn : ops.val z ≠ 0) :
    bands.low x + bands.low a ≤ bands.low z ∧ bands.high z ≤ bands.high x + bands.high a + 1 := by
  have hl : |ops.val p.lo| ≤ |ops.val x * ops.val a| := by
    rw [he]
    simpa using hr.nearest (y := 0) (by simpa using Std.Interchange.binary64.fmt.grid.rep_zero (K := ℚ))
  have hb : |ops.val z| ≤ 2 * |ops.val x * ops.val a| := by
    rcases hz with rfl | rfl
    · have hh : ops.val p.hi = ops.val x * ops.val a - ops.val p.lo := by rw [he]; abel
      rw [hh, two_mul]
      exact (abs_sub _ _).trans (add_le_add_right hl _)
    · exact hl.trans (by rw [two_mul]; exact le_add_of_nonneg_left (abs_nonneg _))
  have ht : ops.val x * ops.val a ≠ 0 := by
    intro h
    rw [h, abs_zero, mul_zero] at hb
    exact hn (abs_nonpos_iff.mp hb)
  obtain ⟨hx, ha⟩ := mul_ne_zero_iff.mp ht
  constructor
  · have hm := (product_multiple_iff hx ha).mpr le_rfl
    have hh := rounded_multiple hr hm
    apply (multiple_iff hn).mp
    rcases hz with rfl | rfl
    · exact hh
    · obtain ⟨i, hi⟩ := hm
      obtain ⟨j, hj⟩ := hh
      exact ⟨i - j, by rw [he, hi, hj, Int.cast_sub, sub_mul]⟩
  · apply (high_le_iff hn).mpr
    apply hb.trans_lt
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, mul_comm _ 2,
      zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), abs_mul]
    exact mul_lt_mul_of_pos_left
      (mul_lt_mul ((high_le_iff hx).mp le_rfl) ((high_le_iff ha).mp le_rfl).le (abs_pos.mpr ha) (by positivity))
      (by norm_num)

/-- Each nonzero stream word inherits a lower bit from its own input product.
The induction keeps that input as a witness for comparisons across products. -/
private theorem stream {o : Ops Binary64}
    (rounds : ∀ x a p, o.twoProduct x a = some p → (ops.val p.hi ≠ 0 ∨ ops.val p.lo ≠ 0) →
      EFT.Add.Rounded Std.Interchange.binary64.fmt (ops.val x * ops.val a) (ops.val p.hi) ∧
        ops.val p.lo = ops.val x * ops.val a - ops.val p.hi)
    (hs : ScaleSpaced xs a) (hw : components? o a xs = some ws) :
    Disjoint ops spaced ws ∧
      ∀ w ∈ ws, ops.val w ≠ 0 → ∃ x ∈ xs, bands.low x + bands.low a ≤ bands.low w := by
  induction xs generalizing ws with
  | nil => cases hw; simp [Expansion.Linear.Disjoint]
  | cons x xs ih =>
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp hw
    obtain ⟨rest, ht, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    obtain ⟨hsep, hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hd, hi⟩ := ih hs ht
    have part (z : Binary64) (hz : z = p.hi ∨ z = p.lo) (hn : ops.val z ≠ 0) :
        bands.low x + bands.low a ≤ bands.low z ∧ bands.high z ≤ bands.high x + bands.high a + 1 := by
      have hn' : ops.val p.hi ≠ 0 ∨ ops.val p.lo ≠ 0 := by
        rcases hz with rfl | rfl
        · exact .inl hn
        · exact .inr hn
      obtain ⟨hr, he⟩ := rounds x a p hp hn'
      exact bounds hr he hz hn
    have before (z : Binary64) (hz : z = p.hi ∨ z = p.lo) (w : Binary64) (hw : w ∈ rest)
        (hz' : ops.val z ≠ 0) (hw' : ops.val w ≠ 0) : spaced.high z ≤ spaced.low w := by
      obtain ⟨y, hy, hb⟩ := hi w hw hw'
      have hh := (part z hz hz').2
      have hs := hsep y hy
      change bands.high z + 1 ≤ bands.low w
      omega
    constructor
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨before _ (.inl rfl), hd⟩⟩
      intro w hw hl hh
      rcases List.mem_cons.mp hw with rfl | hw
      · obtain ⟨hr, he⟩ := rounds x a p hp (.inl hh)
        have := gap hr he hh hl
        change bands.high p.lo + 1 ≤ bands.low p.hi
        omega
      · exact before _ (.inr rfl) w hw hl hh
    · intro w hw hn
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · exact ⟨x, by simp, (part _ (.inr rfl) hn).1⟩
      · exact ⟨x, by simp, (part _ (.inl rfl) hn).1⟩
      · obtain ⟨y, hy, hb⟩ := hi w hw hn
        exact ⟨y, List.mem_cons_of_mem _ hy, hb⟩

theorem product_stream (hs : ScaleSpaced xs a) (h : components? ops a xs = some ws) :
    Disjoint ops spaced ws :=
  (stream (fun _ _ _ => product_round) hs h).1

theorem fused_stream (hs : ScaleSpaced xs a) (h : components? fusedOps a xs = some ws) :
    Disjoint ops spaced ws :=
  (stream (fun _ _ _ hp _ => fused_round hp) hs h).1

end Silmaril.Proofs.Numeric.Expansion.Integration.Packed.Linear
