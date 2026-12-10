module

public import Silmaril.Proofs.Numeric.Expansion.Linear.Scale.Prefix
import Silmaril.Numeric.Expansion.Integration.Packed.Linear.Thms
import Silmaril.Numeric.Expansion.Linear.Thms

/-! Each emitted residual clears the carry and every remaining exact
product. The middle residual must also clear the current product head. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear.Scale

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Integration.Packed Silmaril.Numeric.Expansion.Linear Silmaril.Numeric.Expansion.Linear.Scale
open EFT.Product (Multiple)

variable {o : Ops Binary64} {f : Fast Binary64} {a q x y : Binary64} {xs zs : List Binary64}
variable {k j : Level} {p : Pair Binary64} {s : ℚ}

private def margin (k : Level) : ℤ := if k = .normal then 0 else 1

private theorem link_iff (hk : k ≠ .strong) :
    Link bands k x y ↔ bands.high x + margin k ≤ bands.low y := by
  cases k <;> simp_all [Link, margin] <;> omega

private theorem emit_shape (b : Backend o) (hk : k ≠ .strong) (hs : Shape o bands k zs)
    (h : val x ≠ 0 → Above (bands.high x + margin k) zs) :
    Shape o bands k (emit o x zs) := by
  unfold emit
  split
  · exact hs
  · rename_i hx
    have hn : val x ≠ 0 := b.observe ▸ hx
    refine ⟨hx, (endpoints hn).1, ?_, fun he => (hk he).elim, hs⟩
    intro y hy
    have hy' : val y ≠ 0 := b.observe ▸ (shape_normal hs).1 _ hy
    exact (link_iff hk).2 ((multiple_iff hy').1 (h hn y hy))

private theorem gap (h : Settled s p) (hn : val p.lo ≠ 0) :
    val p.hi ≠ 0 ∧ bands.high p.lo < bands.low p.hi := by
  have hh := relative h
  have hv : val p.hi ≠ 0 := by
    intro hz
    have hl : val p.lo = s := by rw [h.tail, hz, sub_zero]
    rw [hl] at hn hh
    exact (not_le_of_gt (by simpa using
      mul_lt_mul_of_pos_left (show Q (-53) < 1 by norm_num [Q]) (abs_pos.mpr hn))) hh
  obtain ⟨e, hm, he⟩ := Integration.Packed.Linear.rounded_gap h.rounded
  rw [← h.tail] at he
  have hl := (high_le_iff hn).2 he
  have hu := (multiple_iff hv).1 hm
  exact ⟨hv, by omega⟩

private theorem clears_head (h : Settled s p) (hn : val y ≠ 0) (hl : |val y| ≤ |val p.lo|) :
    Multiple (bands.high y + margin k) (val p.hi) := by
  have ht := abs_pos.mp ((abs_pos.mpr hn).trans_le hl)
  obtain ⟨hh, hg⟩ := gap h ht
  have hy := (high_le_iff hn).2 (hl.trans_lt ((high_le_iff ht).1 le_rfl))
  apply (multiple_iff hh).2
  unfold margin
  split <;> omega

private theorem clears_products (b : Backend o) (hk : k ≠ .strong)
    (hs : Shape o bands k (x :: xs)) (hn : val y ≠ 0)
    (ht : |val y| < Q (bands.high x + (bands.low a + margin k - margin j))) :
    ∀ z ∈ xs, Multiple (bands.high y + margin j) (val z * val a) := by
  intro z hz
  by_cases ha : val a = 0
  · exact ⟨0, by simp [ha]⟩
  have hz' : val z ≠ 0 := b.observe ▸ (shape_normal hs).1 _ (by simp [hz])
  apply (product_multiple_iff hz' ha).2
  have := (link_iff hk).1 (hs.2.2.1 _ hz)
  have := (high_le_iff hn).2 ht
  omega

private theorem from_shape (b : Backend o) (g : Ordered f) (hk : k ≠ .strong) (hj : j ≠ .strong)
    (ha : |val a| < Q (bands.low a + margin k - margin j + 53))
    (hs : Shape o bands k xs) (hb : Carry a q xs) (h : scaleFrom? o f a q xs = some zs) :
    Shape o bands j zs := by
  induction xs generalizing q zs with
  | nil =>
    cases h
    exact emit_shape b hj (by trivial) (by simp [Above])
  | cons x xs ih =>
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    obtain ⟨ho, hf⟩ := call_iff.mp hu
    rw [b.observe] at ho
    have hx : val x ≠ 0 := b.observe ▸ hs.1
    have prod := b.product _ _ _ hp
    have sum := b.sum _ _ _ ht
    have fast := g _ _ _ ho hf
    have bound := step_bound hx (hb x (by simp)) prod sum
    have next := carry_next (shape_normal hs)
      (upper fast (scaled_grid hx prod (endpoints hx).1.le) bound)
    have rest := ih hs.2.2.2.2 next hy
    have last : Shape o bands j (emit o u.lo ys) := by
      apply emit_shape b hj rest
      intro hn
      exact from_above b g hy (clears_head fast hn le_rfl)
        (clears_products b hk hs hn (small_tail fast bound ha))
    apply emit_shape b hj last
    intro hn
    have hl := tail_le_right sum
    have m := pair_multiple fast (add_multiple (clears_head (k := j) prod hn hl)
      (clears_head sum hn le_rfl))
    exact emit_above m.2 (from_above b g hy m.1
      (clears_products b hk hs hn (hl.trans_lt (small_tail prod (product_upper hx) ha))))

private theorem transfer (b : Backend o) (g : Ordered f) (hk : k ≠ .strong) (hj : j ≠ .strong)
    (ha : |val a| < Q (bands.low a + margin k - margin j + 53))
    (hs : Shape o bands k xs) (h : scaleRaw? o f xs a = some zs) :
    Shape o bands j zs := by
  cases xs with
  | nil => cases h; trivial
  | cons x xs =>
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    have hx : val x ≠ 0 := b.observe ▸ hs.1
    have prod := b.product _ _ _ hp
    have next := carry_next (shape_normal hs)
      (upper prod (scaled_grid hx prod (endpoints hx).1.le) (product_upper hx))
    apply emit_shape b hj (from_shape b g hk hj ha hs.2.2.2.2 next hy)
    intro hn
    exact from_above b g hy (clears_head prod hn le_rfl)
      (clears_products b hk hs hn (small_tail prod (product_upper hx) ha))

theorem raw_shape (b : Backend o) (g : Ordered f) (hk : k ≠ .strong)
    (hs : Shape o bands k xs) (h : scaleRaw? o f xs a = some zs) :
    Shape o bands k zs := by
  apply transfer b g hk hk _ hs h
  rw [add_sub_cancel_right, shift, mul_comm]
  exact width a

theorem nonadjacent_of_short (b : Backend o) (g : Ordered f)
    (hn : Normal o bands xs) (ha : bands.high a ≤ bands.low a + 52)
    (h : scaleRaw? o f xs a = some zs) : Shape o bands .nonadjacent zs := by
  have hf : Fits o bands := by unfold Fits; rw [b.observe]; exact fits
  apply transfer b g (by decide) (by decide) _ (normal_shape hf hn) h
  change |val a| < Q (bands.low a + 0 - 1 + 53)
  rw [show bands.low a + 0 - 1 + 53 = bands.low a + 52 by omega]
  by_cases hz : val a = 0
  · rw [hz, abs_zero]; exact positive _
  · exact (high_le_iff hz).1 ha

theorem raw_normal (b : Backend o) (g : Ordered f)
    (hn : Normal o bands xs) (h : scaleRaw? o f xs a = some zs) : Normal o bands zs := by
  have hf : Fits o bands := by unfold Fits; rw [b.observe]; exact fits
  exact shape_normal (raw_shape b g (by decide) (normal_shape hf hn) h)

theorem checked_eq_raw (b : Backend o) (g : Ordered f) (hk : k ≠ .strong)
    (hs : Shape o bands k xs) : scale? o f bands k xs a = scaleRaw? o f xs a := by
  cases h : scaleRaw? o f xs a with
  | none => simp [Silmaril.Numeric.Expansion.Linear.scale?, h]
  | some zs => exact scale_iff.mpr ⟨hs, h, raw_shape b g hk hs h⟩

end Silmaril.Proofs.Numeric.Expansion.Linear.Scale
