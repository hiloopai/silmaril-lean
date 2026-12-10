module

public import Silmaril.Numeric.Expansion.Linear.Defs
import Silmaril.Numeric.Expansion.Thms
import Silmaril.Proofs.Numeric.Expansion.Linear.Arithmetic
import Silmaril.Proofs.Numeric.Expansion.Linear.Shape
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith

/-! The downward carry reserves one input quantum below half the low bit
of every frozen word. In the upward pass, strict pair gaps propagate
through a merely nonoverlapping sequence of frozen words.
-/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear

open Silmaril.Numeric.Expansion Silmaril.Numeric.Expansion.Linear

variable {α : Type} {o : Ops α} {f : Fast α} {b : Bands α} {xs zs : List α} {x q : α}

private theorem pow_le {i j : ℤ} (h : i ≤ j) : (2 : ℚ) ^ i ≤ 2 ^ j :=
  zpow_le_zpow_right₀ (by decide) h

private theorem half (i : ℤ) : (2 : ℚ) ^ (i - 1) * 2 = 2 ^ i := by
  rw [← zpow_add_one₀ (by decide : (2 : ℚ) ≠ 0), sub_add_cancel]

private theorem below (hb : Fits o b) {x y : α}
    (hx : o.val x ≠ 0) (hy : o.val y ≠ 0) (h : b.high x ≤ b.low y) :
    |o.val x| < |o.val y| := by
  have hp := zpow_pos (by decide : (0 : ℚ) < 2) (b.low x)
  linarith only [(hb x hx).2.2, (hb y hy).2.1, pow_le h, hp]

/-- If the descending sum leaves a residual, the frozen high cannot
double the exact magnitude: the gap makes the residual smaller than half. -/
private theorem high_lt_double (hb : Fits o b) {h l : α}
    (hh : o.val h ≠ 0) (hl : o.val l ≠ 0) (hg : b.high l < b.low h) :
    |o.val h| < 2 * |o.val h + o.val l| := by
  have hp := zpow_pos (by decide : (0 : ℚ) < 2) (b.low l)
  have ha := abs_sub (o.val h + o.val l) (o.val l)
  rw [add_sub_cancel_right] at ha
  have hr := pow_le (show b.high l ≤ b.low h - 1 by omega)
  linarith only [(hb h hh).2.1, (hb l hl).2.2, hp, hr, half (b.low h), ha]

theorem down_invariant (hb : Fits o b) (tight : TightHigh o b)
    (e : FastExact o f) (g : FastGaps o f b) (hn : Normal o b (x :: xs))
    (h : down? (downOps o f) x xs = some (q, zs)) :
    o.val q ≠ 0 ∧ b.low x ≤ b.low q ∧ Normal o b zs ∧
      ∀ z ∈ zs, |o.val q| + 2 ^ b.low x ≤ 2 ^ (b.low z - 1) := by
  induction xs generalizing x q zs with
  | nil =>
    cases h
    exact ⟨(normal_cons.mp hn).1, le_rfl, normal_nil o b, by simp⟩
  | cons y ys ih =>
    obtain ⟨hx, hbelow, htail⟩ := normal_cons.mp hn
    obtain ⟨⟨t, ts⟩, ht, hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, hp, he⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨htn, hty, hts, hpad⟩ := ih htail ht
    have hxy := hbelow y (by simp)
    have hxt := hxy.trans hty
    have hm := below hb hx htn hxt
    have heq := e _ _ _ hm.le (call_iff.mp hp).2
    obtain ⟨hi, lo, gap⟩ := g _ _ _ hm.le (call_iff.mp hp).2
    have hfloor := (positive_width hb hx).le.trans hxt
    have pad (z : α) (hz : z ∈ ts) :
        |o.val t + o.val x| + 2 ^ b.low x ≤ 2 ^ (b.low z - 1) := by
      linarith only [abs_add_le (o.val t) (o.val x), (hb x hx).2.2, pow_le hxy, hpad z hz]
    dsimp at he
    split at he
    · rename_i hl
      change o.val p.lo = 0 at hl
      cases he
      rw [hl, add_zero] at heq
      have hnz : o.val p.hi ≠ 0 := by
        intro hz
        have ht : o.val t = -o.val x := by linarith only [heq, hz]
        rw [ht, abs_neg] at hm
        exact lt_irrefl _ hm
      refine ⟨hnz, inherits hi (fun _ => hfloor) (fun _ => le_rfl) hnz, hts, ?_⟩
      rw [heq]
      exact pad
    · rename_i hl
      change o.val p.lo ≠ 0 at hl
      cases he
      obtain ⟨hh, hg, _⟩ := gap hl
      have hlow := inherits lo (fun _ => hfloor) (fun _ => le_rfl) hl
      have hnew : |o.val p.lo| + 2 ^ b.low x ≤ 2 ^ (b.low p.hi - 1) := by
        have hr := pow_le (show b.high p.lo ≤ b.low p.hi - 1 by omega)
        linarith only [(hb p.lo hl).2.2, pow_le hlow, hr]
      have htop (z : α) (hz : z ∈ ts) : b.high p.hi ≤ b.low z := by
        have hd := high_lt_double hb hh hl hg
        rw [heq] at hd
        by_contra! hc
        have hle := pow_le (show b.low z ≤ b.high p.hi - 1 by omega)
        have hp := zpow_pos (by decide : (0 : ℚ) < 2) (b.low x)
        linarith only [pad z hz, hd, hle, tight _ hh, half (b.low z), hp]
      refine ⟨hl, hlow, normal_cons.mpr ⟨hh, htop, hts⟩, ?_⟩
      refine List.forall_mem_cons.mpr ⟨hnew, ?_⟩
      intro z hz
      have hle := (positive_width hb hh).le.trans (htop z hz)
      exact hnew.trans (pow_le (sub_le_sub_right hle 1))

/-- Carry an arbitrary lower bit bound as well as the output shape. -/
private theorem up_invariant (hb : Fits o b) (g : FastGaps o f b)
    (hn : Normal o b xs) (h : grow? (upOps o f) xs q = some zs) :
    Shape o b .nonadjacent zs ∧
      ∀ k, (o.val q ≠ 0 → k ≤ b.low q) → (∀ x ∈ xs, k ≤ b.low x) → ∀ z ∈ zs, k ≤ b.low z := by
  induction xs generalizing q zs with
  | nil =>
    cases h
    change Shape o b .nonadjacent (emit o q []) ∧ _
    by_cases hq : o.val q = 0
    · simp [emit, upOps, hq, Shape]
    · simp [emit, upOps, hq, Shape, positive_width hb hq]
  | cons x xs ih =>
    obtain ⟨p, hp, ht⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ts, hs, he⟩ := Option.bind_eq_some_iff.mp ht
    cases he
    obtain ⟨_, hbelow, htail⟩ := normal_cons.mp hn
    obtain ⟨hu, hf⟩ := ih htail hs
    obtain ⟨hm, hp⟩ := call_iff.mp hp
    obtain ⟨hi, lo, gap⟩ := g _ _ _ hm hp
    constructor
    · change Shape o b .nonadjacent (emit o p.lo ts)
      unfold emit
      split
      · exact hu
      · rename_i hl
        obtain ⟨_, hh, hx⟩ := gap hl
        refine ⟨hl, positive_width hb hl, ?_, by simp, hu⟩
        intro z hz
        have hr := hf (b.high p.lo + 1) (fun _ => hh)
          (fun y hy => hx.trans_le (hbelow y hy)) z hz
        exact Or.inl hr
    · intro k hq hxs
      obtain ⟨hx, hrest⟩ := List.forall_mem_cons.mp hxs
      have hout := hf k (inherits hi (fun _ => hx) hq) hrest
      change ∀ z ∈ emit o p.lo ts, k ≤ b.low z
      unfold emit
      split
      · exact hout
      · rename_i hl
        exact List.forall_mem_cons.mpr ⟨inherits lo (fun _ => hx) hq hl, hout⟩

theorem compressRaw_nonadjacent (hb : Fits o b) (tight : TightHigh o b)
    (e : FastExact o f) (g : FastGaps o f b) (hn : Normal o b xs)
    (h : compressRaw? o f xs = some zs) : Shape o b .nonadjacent zs := by
  cases xs with
  | nil => cases h; trivial
  | cons x xs =>
    obtain ⟨⟨q, ts⟩, ht, hz⟩ := Option.bind_eq_some_iff.mp h
    exact (up_invariant hb g (down_invariant hb tight e g hn ht).2.2.1 hz).1

/-- Above a power of two on the same grid there is at least a full
quantum of clearance. This uses the integral-multiple clause of Fits. -/
private theorem clearance (hb : Fits o b) (hn : o.val x ≠ 0) {k : ℤ}
    (hk : b.low x ≤ k) (hm : 2 ^ k < |o.val x|) :
    2 ^ k + 2 ^ b.low x ≤ |o.val x| := by
  let m := (o.val x / 2 ^ b.low x).num
  let n : ℤ := 2 ^ (k - b.low x).toNat
  have hp := zpow_pos (by decide : (0 : ℚ) < 2) (b.low x)
  have hv : |o.val x| = (↑|m| : ℚ) * 2 ^ b.low x := by
    have ht : (m : ℚ) * 2 ^ b.low x = o.val x :=
      (eq_div_iff hp.ne').mp ((Rat.den_eq_one_iff _).mp (hb x hn).1)
    rw [← ht, abs_mul, abs_of_pos hp, Int.cast_abs]
  have he : (2 : ℚ) ^ k = (n : ℚ) * 2 ^ b.low x := by
    dsimp [n]
    rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by decide : (2 : ℚ) ≠ 0)]
    congr 1
    omega
  rw [hv, he] at hm ⊢
  have hh : (n : ℚ) < ↑|m| := lt_of_mul_lt_mul_right hm hp.le
  have hi : n < |m| := by exact_mod_cast hh
  have hle : (n : ℚ) + 1 ≤ (↑|m| : ℚ) := by
    exact_mod_cast (show n + 1 ≤ |m| from hi)
  simpa [add_mul] using mul_le_mul_of_nonneg_right hle hp.le

/-- A separated high word cannot cross an upper power-of-two bound
on the exact sum. It may land on the boundary. -/
private theorem high_ceiling (hb : Fits o b) {h l : α} {k : ℤ}
    (hg : o.val l ≠ 0 → o.val h ≠ 0 ∧ b.high l < b.low h)
    (hm : |o.val h + o.val l| ≤ 2 ^ k) : |o.val h| ≤ 2 ^ k := by
  by_cases hl : o.val l = 0
  · simpa [hl] using hm
  obtain ⟨hh, hg⟩ := hg hl
  by_contra! hc
  rcases le_or_gt (b.low h) k with hle | hlt
  · have ha := abs_sub (o.val h + o.val l) (o.val l)
    rw [add_sub_cancel_right] at ha
    have hp := zpow_pos (by decide : (0 : ℚ) < 2) (b.low l)
    linarith only [ha, clearance hb hh hle hc, hm, (hb l hl).2.2, pow_le hg.le, hp]
  · have hle := pow_le (show k ≤ b.low h - 1 by omega)
    linarith only [high_lt_double hb hh hl hg, (hb h hh).2.1, hm, hle, half (b.low h)]

private theorem down_eq (hb : Fits o b) (tight : TightHigh o b)
    (e : FastExact o f) (g : FastGaps o f b) (hn : Normal o b (x :: xs)) :
    down? (downOps o f) x xs = down? { o with twoSum := f } x xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hx, hbelow, htail⟩ := normal_cons.mp hn
    rw [down?, down?, ← ih htail]
    cases ht : down? (downOps o f) y ys with
    | none => rfl
    | some r =>
      obtain ⟨t, ts⟩ := r
      obtain ⟨htn, hty, _⟩ := down_invariant hb tight e g htail ht
      have hm := below hb hx htn ((hbelow y (by simp)).trans hty)
      simp [downOps, call?, hm.le]
      rfl

private theorem up_eq (hb : Fits o b) (e : FastExact o f) (g : FastGaps o f b)
    (hn : Normal o b xs) (hq : ∀ x ∈ xs, |o.val q| ≤ 2 ^ b.low x) :
    grow? (upOps o f) xs q = grow? { o with twoSum := fun a y => f y a } xs q := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hbelow, htail⟩ := normal_cons.mp hn
    have hc := hq x (by simp)
    have hm := hc.trans (hb x hx).2.1
    have he : (upOps o f).twoSum q x = f x q := ite_eq_left hm
    rw [grow?, grow?, he]
    cases ht : f x q with
    | none => simp [ht]
    | some p =>
      have hg := (g _ _ _ hm ht).2.2
      have hh : |o.val p.hi| ≤ 2 ^ b.high x := by
        refine high_ceiling hb (fun hl => ⟨(hg hl).1, (hg hl).2.1⟩) ?_
        rw [e _ _ _ hm ht]
        linarith only [hc, (hb x hx).2.2, abs_add_le (o.val x) (o.val q)]
      have hr := ih htail (fun y hy => hh.trans (pow_le (hbelow y hy)))
      simp only [ht, Option.bind_eq_bind, Option.bind_some, hr]
      rfl

theorem compressRaw_eq_passes (hb : Fits o b) (tight : TightHigh o b)
    (e : FastExact o f) (g : FastGaps o f b) (hn : Normal o b (x :: xs)) :
    compressRaw? o f (x :: xs) =
      (down? { o with twoSum := f } x xs).bind fun r =>
        grow? { o with twoSum := fun a y => f y a } r.2 r.1 := by
  rw [compressRaw?, ← down_eq hb tight e g hn]
  cases ht : down? (downOps o f) x xs with
  | none => rfl
  | some r =>
    obtain ⟨q, ts⟩ := r
    obtain ⟨_, _, hts, hpad⟩ := down_invariant hb tight e g hn ht
    refine up_eq hb e g hts ?_
    intro y hy
    have hp := zpow_pos (by decide : (0 : ℚ) < 2) (b.low x)
    have hle := pow_le (show b.low y - 1 ≤ b.low y by omega)
    linarith only [hpad y hy, hp, hle]

end Silmaril.Proofs.Numeric.Expansion.Linear
