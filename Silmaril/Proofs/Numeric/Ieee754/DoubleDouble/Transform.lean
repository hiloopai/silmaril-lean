module

public import Silmaril.Numeric.Ieee754.DoubleDouble.Defs
import Silmaril.Numeric.Exact.Thms
import Silmaril.Numeric.Ieee754.Precision.Binary.Thms
import Silmaril.Proofs.Numeric.Ieee754.DoubleDouble.Residual
import Mathlib.Tactic.Linarith

/-! Link the exact residual argument to packed IEEE binary64 and canonical exact values. -/

public section

namespace Silmaril.Proofs.Numeric.Ieee754.DoubleDouble

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.DoubleDouble
open Silmaril.Numeric.Ieee754.Std

local notation "fmt64" => Interchange.binary64.fmt

private theorem nearest {g : Grid} {s : Bool} {x r c : ℚ}
    (h : g.RoundMag .nearestTiesToEven s x r) (hc : g.Rep c) :
    |x - r| ≤ |x - c| := by
  rw [abs_sub_comm x r, abs_sub_comm x c]
  exact Precision.nearest_le h hc

theorem sum_residual_rep {g : Std.Grid} {a b r : ℚ} {s : Bool} (hp : 1 ≤ g.prec)
    (ha : g.Rep |a|) (hb : g.Rep |b|) (hr : g.RoundMag .nearestTiesToEven s |a + b| r) :
    g.Rep (abs (|a + b| - r)) :=
  residual_rep hp ha hb hr.rep (fun _ hc => nearest hr hc)

private theorem abs_signed (s : Bool) {r : ℚ} (hr : 0 ≤ r) : |Std.signed s r| = r := by
  cases s <;> simp [Std.signed, abs_of_nonneg hr]

private theorem value_spec {x : Binary64} {a : ℚ} (hx : value? x = some a) :
    (fmt64).grid.Rep |a| ∧ |a| ≤ (fmt64).maxFinite := by
  unfold value? at hx
  split at hx
  · rename_i s m hd
    obtain ⟨hr, hm⟩ := Precision.datum_finite hd
    rw [← Option.some.inj hx, abs_signed _ (Grid.rep_nonneg hr)]
    exact ⟨hr, hm⟩
  · contradiction

theorem toRat?_eq_some_iff {x : DoubleDouble} {q : ℚ} :
    x.toRat? = some q ↔ ∃ h l, value? x.hi = some h ∧ value? x.lo = some l ∧ h + l = q := by
  unfold toRat?
  cases value? x.hi <;> cases value? x.lo <;> simp

private theorem dyadic_of_rep {a : ℚ} (ha : (fmt64).grid.Rep |a|) :
    ∃ d : Dyadic, d.toRat = a := by
  obtain ⟨n, e, _, _, h⟩ := ha
  let d := Silmaril.Numeric.Exact.Dyadic.ofScaled n e
  have hd : d.toRat = |a| := by simp [d, h]
  rcases le_total 0 a with hp | hn
  · exact ⟨d, hd.trans (abs_of_nonneg hp)⟩
  · exact ⟨-d, by simp [Dyadic.toRat_neg, hd, abs_of_nonpos hn]⟩

theorem dyadic_value (x : DoubleDouble) : x.toDyadic?.map Dyadic.toRat = x.toRat? := by
  unfold toDyadic? toRat?
  cases ha : value? x.hi <;> cases hb : value? x.lo <;> simp
  obtain ⟨d, hd⟩ := dyadic_of_rep (value_spec ha).1
  obtain ⟨e, he⟩ := dyadic_of_rep (value_spec hb).1
  rw [← hd, ← he, ← Dyadic.toRat_add, Silmaril.Numeric.Exact.Dyadic.ofRat?_toRat]
  exact ⟨_, rfl, rfl⟩

private theorem rounded (q : ℚ) :
    ∃ r, (fmt64).grid.RoundMag .nearestTiesToEven (decide (q < 0)) |q| r ∧
      value? (rn q) = if (fmt64).maxFinite < r then none else some (Std.signed (decide (q < 0)) r) := by
  obtain ⟨r, _, hr, _, hd, _⟩ := Binary.ofRatWith_spec (F := Interchange.binary64)
    .nearestTiesToEven q
  refine ⟨r, by simpa using hr, ?_⟩
  rw [value?, rn, hd]
  split_ifs <;> rfl

theorem rn_finite_of_le {q : ℚ} (hq : |q| ≤ (fmt64).maxFinite) : ∃ h, value? (rn q) = some h := by
  rw [value?, rn, (Precision.ofRatWith_error (F := Interchange.binary64) q hq).1]
  exact ⟨_, rfl⟩

theorem round_spec {q h : ℚ} (hh : value? (rn q) = some h) :
    (fmt64).grid.RoundMag .nearestTiesToEven (decide (q < 0)) |q| |h| ∧
      |h| ≤ (fmt64).maxFinite ∧ |q - h| = abs (|q| - |h|) := by
  obtain ⟨r, hr, hv⟩ := rounded q
  rw [hh] at hv
  split at hv
  · contradiction
  · rename_i hm
    rw [Option.some.inj hv, abs_signed _ (Grid.rep_nonneg hr.rep)]
    refine ⟨hr, le_of_not_gt hm, ?_⟩
    by_cases hn : q < 0
    · simp only [Std.signed, hn, decide_true, ↓reduceIte, abs_of_neg hn]
      rw [show -q - r = -(q - -r) by ring, abs_neg]
    · simp [Std.signed, hn, abs_of_nonneg (le_of_not_gt hn)]

private theorem exact_round {q : ℚ} (hq : (fmt64).grid.Rep |q|) (hm : |q| ≤ (fmt64).maxFinite) :
    value? (rn q) = some q := by
  obtain ⟨h, hh⟩ := rn_finite_of_le hm
  obtain ⟨hr, _, he⟩ := round_spec hh
  have hz := nearest hr hq
  rw [← he, sub_self, abs_zero] at hz
  exact hh.trans (congrArg some (sub_eq_zero.mp (abs_nonpos_iff.mp hz)).symm)

private theorem exact_tail {x : DoubleDouble} {q h : ℚ}
    (hx : x.toRat? = some q) (hh : value? (rn q) = some h) :
    value? (rn (q - h)) = some (q - h) := by
  obtain ⟨hr, _, he⟩ := round_spec hh
  obtain ⟨a, b, ha, hb, rfl⟩ := toRat?_eq_some_iff.mp hx
  obtain ⟨ra, _⟩ := value_spec ha
  obtain ⟨rb, mb⟩ := value_spec hb
  apply exact_round <;> rw [he]
  · exact sum_residual_rep (fmt64).one_le_prec ra rb hr
  · calc
      _ ≤ abs (|a + b| - |a|) := nearest hr ra
      _ ≤ |(a + b) - a| := abs_abs_sub_abs_le_abs_sub _ _
      _ ≤ _ := by rwa [add_sub_cancel_left]

private theorem sum_value {a b : Binary64} {v w : ℚ} (hh : value? a = some v)
    (hl : value? b = some w) : (DoubleDouble.mk a b).toRat? = some (v + w) := by
  simp [toRat?, hh, hl]

private theorem split_value {q h : ℚ} (hh : value? (rn q) = some h) :
    split? q = some ⟨rn q, rn (q - h)⟩ := by
  simp [split?, hh]

theorem normalize_exact {x : DoubleDouble} {q h : ℚ}
    (hx : x.toRat? = some q) (hh : value? (rn q) = some h) :
    let z := DoubleDouble.mk (rn q) (rn (q - h))
    x.normalize? = some z ∧ value? z.lo = some (q - h) ∧ z.toRat? = some q ∧ z.Normalized := by
  have hl := exact_tail hx hh
  dsimp only
  have hs : (DoubleDouble.mk (rn q) (rn (q - h))).toRat? = some q := by
    rw [sum_value hh hl, add_sub_cancel]
  have hz : x.normalize? = some ⟨rn q, rn (q - h)⟩ := by
    rw [normalize?, hx, Option.bind_some, split_value hh]
  have hn : (DoubleDouble.mk (rn q) (rn (q - h))).Normalized := ⟨q, hs, rfl⟩
  exact ⟨hz, hl, hs, hn⟩

theorem normalized_nearest {x : DoubleDouble} {h l : ℚ}
    (hn : x.Normalized) (hh : value? x.hi = some h) (hl : value? x.lo = some l)
    {c : ℚ} (hc : (fmt64).grid.Rep |c|) : |l| ≤ |h + l - c| := by
  obtain ⟨q, hq, hi⟩ := hn
  simp [toRat?, hh, hl] at hq
  subst q
  rw [hi] at hh
  obtain ⟨hr, _, he⟩ := round_spec hh
  rw [add_sub_cancel_left] at he
  exact he.le.trans ((nearest hr hc).trans (abs_abs_sub_abs_le_abs_sub _ _))

theorem normalize_spec {x z : DoubleDouble} (hz : x.normalize? = some z) :
    z.toRat? = x.toRat? ∧ z.Normalized ∧ z.normalize? = some z := by
  obtain ⟨q, hq, hs⟩ := Option.bind_eq_some_iff.mp hz
  obtain ⟨h, hh, _⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨hy, _, hv, hn⟩ := normalize_exact hq hh
  have eq := Option.some.inj (hy.symm.trans hz)
  rw [eq] at hv hn
  exact ⟨hv.trans hq.symm, hn, by rw [normalize?, hv, ← hq]; exact hz⟩

theorem add_spec {x y z : DoubleDouble} {a b : ℚ}
    (hx : x.toRat? = some a) (hy : y.toRat? = some b) (hz : add? x y = some z) :
    z.Normalized ∧ ∃ h l, value? (rn (a + b)) = some h ∧
      value? (rn (a + b - h)) = some l ∧ z.toRat? = some (h + l) ∧
      ∀ c : ℚ, (fmt64).grid.Rep |c| → |h + l - (a + b)| ≤ |a + b - h - c| := by
  unfold add? at hz
  obtain ⟨a', ha, hz⟩ := Option.bind_eq_some_iff.mp hz
  obtain ⟨b', hb, hz⟩ := Option.bind_eq_some_iff.mp hz
  rw [hx, Option.some.injEq] at ha
  rw [hy, Option.some.injEq] at hb
  subst a' b'
  obtain ⟨t, ht, hnz⟩ := Option.bind_eq_some_iff.mp hz
  obtain ⟨h, hh, _⟩ := Option.bind_eq_some_iff.mp ht
  have heq := Option.some.inj ((split_value hh).symm.trans ht)
  obtain ⟨hv, hn, _⟩ := normalize_spec hnz
  obtain ⟨q, hq, _⟩ := show z.Normalized from hn
  rw [hv, ← heq] at hq
  obtain ⟨_, l, _, hl, _⟩ := toRat?_eq_some_iff.mp hq
  change value? (rn (a + b - h)) = some l at hl
  refine ⟨hn, h, l, hh, hl, ?_, ?_⟩
  · rw [hv, ← heq]
    exact sum_value hh hl
  · intro c hc
    obtain ⟨hr, _, he⟩ := round_spec hl
    rw [show h + l - (a + b) = -(a + b - h - l) by ring, abs_neg, he]
    exact (nearest hr hc).trans (abs_abs_sub_abs_le_abs_sub _ _)

theorem compose_error {q h l u η : ℚ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hη : 0 ≤ η)
    (hh : |q - h| ≤ max (u * |q|) η) (hl : |q - h - l| ≤ max (u * |q - h|) η) :
    |h + l - q| ≤ max (u ^ 2 * |q|) η := by
  rw [show h + l - q = -(q - h - l) by ring, abs_neg]
  refine hl.trans (max_le ?_ (le_max_right _ _))
  rcases le_max_iff.mp hh with hrel | habs
  · rw [pow_two, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hrel hu).trans (le_max_left _ _)
  · exact (mul_le_mul_of_nonneg_left habs hu).trans
      ((mul_le_of_le_one_left hη hu').trans (le_max_right _ _))

private theorem pair_multiple {x : DoubleDouble} {a : ℚ} (ha : x.toRat? = some a) :
    Multiple (fmt64).qmin a := by
  obtain ⟨_, _, hh, hl, rfl⟩ := toRat?_eq_some_iff.mp ha
  exact (Multiple.of_rep rfl (value_spec hh).1).add (Multiple.of_rep rfl (value_spec hl).1)

-- A tiny exact input on the binary64 lattice rounds exactly. This extra
-- hypothesis is available for sums and differences but not arbitrary products.
private theorem lattice_error {q h : ℚ} (hq : Multiple (fmt64).qmin q)
    (hh : value? (rn q) = some h) : |q - h| ≤ (2 : ℚ) ^ (-53 : ℤ) * |q| := by
  obtain ⟨hr, _, he⟩ := round_spec hh
  rw [he]
  rcases le_total ((2 : ℚ) ^ (fmt64).emin) |q| with hn | ht
  · rw [abs_sub_comm, mul_comm]
    have err := Precision.normal_error (f := fmt64) hn hr
    rwa [show -((fmt64).prec : ℤ) = -53 by decide] at err
  · have hb : |q| ≤ (2 : ℚ) ^ (fmt64).grid.prec * 2 ^ (fmt64).qmin := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      exact ht.trans (zpow_le_zpow_right₀ (by norm_num) (by decide))
    have hrep := hq.rep (g := (fmt64).grid) (by simp [BinFormat.grid, Grid.Admits])
      (fmt64).one_le_prec hb
    have hz := nearest hr hrep
    rw [sub_self, abs_zero] at hz
    exact hz.trans (by positivity)

theorem add_error {x y z : DoubleDouble} {a b : ℚ}
    (hx : x.toRat? = some a) (hy : y.toRat? = some b) (hz : add? x y = some z) :
    ∃ v, z.toRat? = some v ∧ |v - (a + b)| ≤ (2 : ℚ) ^ (-106 : ℤ) * |a + b| := by
  obtain ⟨_, h, l, hh, hl, hv, _⟩ := add_spec hx hy hz
  have hq := (pair_multiple hx).add (pair_multiple hy)
  have he : Multiple (fmt64).qmin (a + b - h) := by
    rw [sub_eq_add_neg]
    exact hq.add (Multiple.of_rep rfl (value_spec hh).1).neg
  refine ⟨_, hv, ?_⟩
  have err := compose_error (u := (2 : ℚ) ^ (-53 : ℤ)) (η := 0)
    (by positivity) (by norm_num) le_rfl
    ((lattice_error hq hh).trans (le_max_left _ _)) ((lattice_error he hl).trans (le_max_left _ _))
  rw [max_eq_left (by positivity), pow_two, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)] at err
  exact err

end Silmaril.Proofs.Numeric.Ieee754.DoubleDouble
