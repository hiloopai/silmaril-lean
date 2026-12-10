module

public import Silmaril.Numeric.Expansion.Linear.FastSum.Defs
import Silmaril.Numeric.Expansion.Linear.Thms
import Mathlib.Tactic.Linarith

/-! A nonzero residual raises a common lower bit boundary on the carry
and every unread word. A zero residual leaves that boundary unchanged.
-/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear.FastSum

open Silmaril.Numeric.Expansion Silmaril.Numeric.Expansion.Linear
open Silmaril.Numeric.Expansion.Linear.FastSum

variable {α : Type} {o : Ops α} {b : Bands α} {f : Fast α}
variable {p d k : ℤ} {xs ys zs : List α} {x q : α}

theorem two_mono {i j : ℤ} (h : i ≤ j) : (2 : ℚ) ^ i ≤ 2 ^ j :=
  zpow_le_zpow_right₀ (by decide) h

theorem width_pos (hb : Fits o b) (h : o.val x ≠ 0) : b.low x < b.high x := by
  by_contra! hc
  linarith only [(hb x h).2.2, abs_pos.mpr h, two_mono hc]

private theorem budget_mem {m : ℚ} (hb : Budget o b p m xs) (hx : x ∈ xs) :
    m ≤ 2 ^ (b.low x + p) := by
  induction xs generalizing m with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb.1
    · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (ih hb.2 hx)

private theorem floor_exists (b : Bands α) (xs : List α) : ∃ k, ∀ y ∈ xs, k ≤ b.low y := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨min (b.low x) k, List.forall_mem_cons.mpr
      ⟨min_le_left .., fun y hy => (min_le_right ..).trans (hk y hy)⟩⟩

private def spaced (b : Bands α) (d : ℤ) : Bands α := ⟨b.low, fun x => b.high x + d⟩

/-- The carry can exceed the consumed input mass by less than one
quantum of the current common lower boundary. -/
private def Pass (o : Ops α) (b : Bands α) (p d : ℤ) (q : α) (xs zs : List α) : Prop :=
  ∀ (m : ℚ) (k : ℤ), Budget o b (p - d) m xs →
    (o.val q ≠ 0 → k ≤ b.low q) → (∀ x ∈ xs, k ≤ b.low x) →
    |o.val q| < m + 2 ^ k →
    Normal o (spaced b d) zs ∧ ∀ z ∈ zs, k ≤ b.low z

private theorem finish : Pass o b p d q [] (emit o q []) := by
  intro _ _ _ hq _ _
  refine ⟨emit_normal .., ?_⟩
  unfold emit
  split <;> simp_all

private theorem advance (hb : Fits o b) (hd : 0 ≤ d) {r : Pair α}
    (s : Step o b p d q x r) (ht : Pass o b p d r.hi xs zs) :
    Pass o b p d q (x :: xs) (emit o r.lo zs) := by
  intro m k budget hq hxs carry
  obtain ⟨hx, htail⟩ := List.forall_mem_cons.mp hxs
  have floor (z : α) (h : Inherits o b q x z) (hz : o.val z ≠ 0) : k ≤ b.low z := by
    rcases h with h | ⟨hn, h⟩ | ⟨_, h⟩
    · contradiction
    · exact (hq hn).trans h
    · exact hx.trans h
  let M := m + |o.val x|
  have upper : |o.val q + o.val x| < M + 2 ^ k := by
    dsimp [M]
    linarith only [carry, abs_add_le (o.val q) (o.val x)]
  have eq := s.exactSum
  unfold emit
  split
  · rename_i hl
    rw [hl, add_zero] at eq
    exact ht M k budget.2 (floor _ s.high) htail (eq ▸ upper)
  · rename_i hl
    have hk := floor _ s.low hl
    let K := b.high r.lo + d
    have lower : ∀ y ∈ xs, K ≤ b.low y := by
      intro y hy
      by_contra! hc
      have he := two_mono (show b.low y + (p - d) ≤ b.high r.lo - 1 + p by omega)
      have hm : M ≤ 2 ^ (b.low y + (p - d)) := budget_mem budget.2 hy
      linarith only [upper, s.threshold hl, hm, he, two_mono hk, (hb _ hl).2.1]
    have hc : |o.val r.hi| < M + 2 ^ K := by
      have ha := abs_sub (o.val r.hi + o.val r.lo) (o.val r.lo)
      rw [add_sub_cancel_right, eq] at ha
      have he := two_mono (show b.high r.lo ≤ K by omega)
      linarith only [ha, upper, two_mono hk, (hb _ hl).2.2, he]
    obtain ⟨hn, hf⟩ := ht M K budget.2 (fun _ => s.gap hl) lower hc
    refine ⟨normal_cons.mpr ⟨hl, hf, hn⟩, List.forall_mem_cons.mpr ⟨hk, ?_⟩⟩
    have hw := width_pos hb hl
    exact fun y hy => (show k ≤ K by omega).trans (hf y hy)

private theorem grow_pass (hb : Fits o b) (hd : 0 ≤ d) (s : Laws o b f p d)
    (h : grow? o xs q = some zs) : Pass o b p d q xs zs := by
  induction xs generalizing q zs with
  | nil => cases h; exact finish
  | cons x xs ih =>
    obtain ⟨r, hr, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    exact advance hb hd (s.sum _ _ _ hr) (ih hs)

private theorem accumulate_spaced (hb : Fits o b) (hd : 0 ≤ d) (s : Laws o b f p d)
    (hm : Budget o b (p - d) 0 xs) (h : accumulate? o f xs = some zs) :
    Normal o (spaced b d) zs := by
  match xs with
  | [] => cases h; exact normal_nil ..
  | [x] => cases h; exact emit_normal ..
  | x :: y :: ts =>
    obtain ⟨r, hr, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨us, hu, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    obtain ⟨ho, hr⟩ := call_iff.mp hr
    have sf := s.fast _ _ _ ho hr
    have rev : Step o b p d x y r :=
      ⟨sf.exactSum.trans (add_comm ..), sf.high.imp_right Or.symm, sf.low.imp_right Or.symm,
       sf.gap, by rw [add_comm]; exact sf.threshold⟩
    obtain ⟨k, hk⟩ := floor_exists b (x :: y :: ts)
    obtain ⟨hx, htail⟩ := List.forall_mem_cons.mp hk
    have hi := advance hb hd rev (grow_pass hb hd s hu)
    exact (hi _ k hm.2 (fun _ => hx) htail (by simp; positivity)).1

theorem normal_of_budget (hb : Fits o b) (s : Laws o b f p 0)
    (hm : Budget o b p 0 (merge o xs ys)) (h : fastSumRaw? o f xs ys = some zs) :
    Normal o b zs := by
  have hn := accumulate_spaced hb le_rfl s (by simpa using hm) h
  simpa [spaced] using hn

private theorem spaced_nonadjacent (hb : Fits o b) (h : Normal o (spaced b 1) zs) :
    Shape o b .nonadjacent zs := by
  induction zs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hn, hl, ht⟩ := normal_cons.mp h
    exact ⟨hn, width_pos hb hn, fun y hy => Or.inl (hl y hy), by simp, ih ht⟩

theorem nonadjacent_of_budget (hb : Fits o b) (s : Laws o b f p 1)
    (hm : Budget o b (p - 1) 0 (merge o xs ys)) (h : fastSumRaw? o f xs ys = some zs) :
    Shape o b .nonadjacent zs := by
  exact spaced_nonadjacent hb (accumulate_spaced hb (by decide) s hm h)

end Silmaril.Proofs.Numeric.Expansion.Linear.FastSum
