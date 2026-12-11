module

public import Silmaril.Numeric.Approx.Witness.Nearest
public import Silmaril.Numeric.Approx.Witness.IEEEThms
import Silmaril.Numeric.Approx.Formats.Thms
import Silmaril.Numeric.Ieee754.Precision.Extended80.Thms
import Silmaril.Numeric.Ieee754.Std.CoreBridge

/-! Signed finite operations, nearest-even delivery and propagation. -/

public section

namespace Silmaril.Proofs.Numeric.Approx.Witness

open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754
open Silmaril.Numeric.Approx.ErasedWitness

variable {a b c q : ℚ} {ex ey ez : ℝ} {F : Std.Interchange} {f : Std.BinFormat}

/-- A numeric outcome may carry either sign at exact zero. -/
private def NumericOutcome (e : Std.Exact ℚ) (q : ℚ) : Prop :=
  ∃ s, e = .num s |q| ∧ Std.signed s |q| = q

private theorem signed_abs (q : ℚ) : Std.signed (decide (q < 0)) |q| = q := by
  by_cases h : q < 0
  · simp [Std.signed, h, abs_of_neg h]
  · simp [Std.signed, h, abs_of_nonneg (not_lt.mp h)]

private theorem decode_fin {d : Std.Datum} (h : toValue d = Value.finite q) :
    ∃ s m, d = .fin s m ∧ Std.signed s m = q := by
  obtain ⟨s, m, hd, hq⟩ := (Formats.datum_finite_iff d q).mp h
  exact ⟨s, m, hd, Rat.cast_injective hq⟩

private theorem add_num {d e : Std.Datum}
    (hd : toValue d = Value.finite a) (he : toValue e = Value.finite b) :
    NumericOutcome (Std.exactAdd .nearestTiesToEven d e) (a + b) := by
  obtain ⟨s, m, rfl, hs⟩ := decode_fin hd
  obtain ⟨t, n, rfl, ht⟩ := decode_fin he
  change NumericOutcome (Std.ofSigned _ _) _
  rw [hs, ht]
  by_cases h : a + b = 0
  · rw [h, Std.ofSigned, ite_eq_left rfl]
    exact ⟨Std.sumZeroSign .nearestTiesToEven s t, by simp, by simp [Std.signed]⟩
  · rw [Std.ofSigned, ite_eq_right h]
    exact ⟨_, rfl, signed_abs _⟩

private theorem mul_num (e : Std.Encoding) (u v : Std.Fields)
    (hu : toValue (e.decode u) = Value.finite b) (hv : toValue (e.decode v) = Value.finite c) :
    NumericOutcome (Std.exactMul (e.decode u) (e.decode v)) (b * c) := by
  obtain ⟨s, m, hm, hs⟩ := decode_fin hu
  obtain ⟨t, n, hn, ht⟩ := decode_fin hv
  have h0 := mul_nonneg (e.decode_nonneg _ _ _ hm) (e.decode_nonneg _ _ _ hn)
  have h : Std.signed (s ^^ t) (m * n) = b * c := by rw [Std.CoreBridge.signed_mul, hs, ht]
  have he : |b * c| = m * n := by rw [← h]; cases s ^^ t <;> simp [Std.signed, abs_of_nonneg h0]
  rw [hm, hn]
  exact ⟨s ^^ t, by rw [he]; rfl, by rw [he, h]⟩

private theorem nearest_signed {s : Bool} (hs : Std.signed s |q| = q) :
    Std.signed s (Precision.nearest f s |q|) = rounded f q := by
  rcases lt_trichotomy q 0 with h | rfl | h
  · cases s
    · exact False.elim (h.not_ge (hs ▸ abs_nonneg q))
    · simp [rounded, h]
  · simp [rounded, Precision.nearest, Std.CoreBridge.roundMagQ_zero, Std.signed]
  · cases s
    · simp [rounded, h.not_gt]
    · exact False.elim (h.not_ge (hs ▸ neg_nonpos.mpr (abs_nonneg q)))

private theorem rounded_error (hq : |q| ≤ f.maxFinite) :
    |(rounded f q : ℝ) - (q : ℝ)| ≤ (Precision.errorBound f |q| : ℝ) := by
  let s := decide (q < 0)
  have h := Precision.finite_error (abs_nonneg q) hq
    (Std.roundQ_spec f .afterRounding .nearestTiesToEven s (abs_nonneg q))
  have he := (Precision.signed_error s |q| _).le.trans h.2
  change |rounded f q - Std.signed (decide (q < 0)) (abs q)| ≤ Precision.errorBound f |q| at he
  rw [signed_abs] at he
  exact_mod_cast he

private theorem binary_deliver {e : Std.Exact ℚ} (h : NumericOutcome e q)
    (hq : |q| ≤ F.fmt.maxFinite) :
    toValue (Binary.deliver F .nearestTiesToEven e).value = Value.finite (rounded F.fmt q) := by
  obtain ⟨s, rfl, hs⟩ := h
  rw [Formats.binary_value, (Binary.deliver_num_error s (abs_nonneg q) hq).1,
    Formats.datum_fin, nearest_signed hs]

theorem binary_add_mul {x y z : BinaryReal F}
    (hx : Witness.Finite x a x.actual.out ex) (hy : Witness.Finite y b y.actual.out ey)
    (hz : Witness.Finite z c z.actual.out ez)
    (hm : |b * c| ≤ F.fmt.maxFinite) (ha : |a + rounded F.fmt (b * c)| ≤ F.fmt.maxFinite) :
    Witness.error (x + y * z) ≤ ENNReal.ofReal (addMulBudget F.fmt a b c z.actual.out ex ey ez) := by
  have hp : toValue (y.approx * z.approx) = Value.finite (rounded F.fmt (b * c)) :=
    binary_deliver (mul_num F.encoding y.approx.fields z.approx.fields hy.approx_eq hz.approx_eq) hm
  have hr : toValue (x.approx + y.approx * z.approx) =
      Value.finite (rounded F.fmt (a + rounded F.fmt (b * c))) :=
    binary_deliver (add_num hx.approx_eq hp) ha
  exact Witness.erased_add_mul hx hy hz hp (by simpa only [Rat.cast_mul] using rounded_error hm)
    hr (by simpa only [Rat.cast_add] using rounded_error ha)

variable {pc : BitVec 2}

private theorem x87_grid (hc : (Witness.X87.encoding? pc).map Std.Encoding.fmt = some f) :
    Witness.X87.encoding? pc = some { Std.X87.encoding .hardware with fmt := f } ∧
    f.prec ≤ Std.BinFormat.x87Extended.prec ∧ Std.BinFormat.x87Extended.qmin ≤ f.qmin ∧
    f.maxFinite ≤ Std.BinFormat.x87Extended.maxFinite := by
  unfold Witness.X87.encoding? at hc ⊢
  split at hc <;> simp_all only [Option.map_some, Option.some.injEq, Option.map_none, reduceCtorEq]
  all_goals subst f; exact ⟨by trivial, by decide, by decide, by decide +kernel⟩

private theorem x87_pack {s : Bool} (hc : (Witness.X87.encoding? pc).map Std.Encoding.fmt = some f)
    (hq : |q| ≤ f.maxFinite) :
    let res := Std.Datum.fin s (Precision.nearest f s |q|)
    let raw := X87Extended80.ofFields (Std.X87.encode res)
    raw.canonical? = some raw ∧ raw.datum = res := by
  obtain ⟨_, hp, he, hmax⟩ := x87_grid hc
  have hr := f.grid.roundMagQ_spec f.one_le_prec .nearestTiesToEven s (abs_nonneg q)
  have hg : Std.BinFormat.x87Extended.grid.Rep (Precision.nearest f s |q|) := by
    obtain ⟨n, e, hn, ha, hv⟩ := hr.rep
    refine ⟨n, e, hn.trans_le (Nat.pow_le_pow_right (by decide) hp), ?_, hv⟩
    simpa [Std.Grid.Admits, Std.BinFormat.grid] using he.trans (ha f.qmin (by simp [Std.BinFormat.grid]))
  have hm : Precision.nearest f s |q| ≤ f.maxFinite := by
    obtain ⟨d, u, hd, hu, h | h⟩ := hr.bounds
    · exact h.le.trans (hd.2.1.trans hq)
    · exact h.le.trans (hu.2.2 _ f.rep_maxFinite hq)
  exact (Precision.Extended80.encode_finite s hg (hm.trans hmax)).2

private def x87Exact (op : Witness.X87.Op) (x y : X87Real) : Std.Exact ℚ :=
  match op with
  | .add => Std.exactAdd .nearestTiesToEven x.approx.raw.datum y.approx.raw.datum
  | .mul => Std.exactMul x.approx.raw.datum y.approx.raw.datum

private theorem x87_deliver (op : Witness.X87.Op) (x y : X87Real)
    (hc : (Witness.X87.encoding? pc).map Std.Encoding.fmt = some f)
    (h : NumericOutcome (x87Exact op x y) q) (hq : |q| ≤ f.maxFinite) :
    ∃ t, x87? op pc 0 x y = some t ∧ toValue t.value.approx = Value.finite (rounded f q) := by
  let e := { Std.X87.encoding .hardware with fmt := f }
  let d := Std.deliverQ f .afterRounding .nearestTiesToEven (x87Exact op x y)
  let raw := X87Extended80.ofFields (Std.X87.encode d.1)
  obtain ⟨s, he, hs⟩ := h
  have hd : Std.Deliver f .afterRounding .nearestTiesToEven (x87Exact op x y) d.1 d.2 :=
    Std.deliverQ_spec _ _ _ _
  rw [he, Std.Deliver, abs_abs] at hd
  have hr := (Precision.finite_error (abs_nonneg q) hq hd).1
  have hraw : raw.canonical? = some raw ∧ raw.datum = d.1 := by
    unfold raw
    rw [hr]
    exact x87_pack hc hq
  let v : Formats.Supported80 := ⟨raw, by rw [hraw.1]; simp⟩
  have hv : Formats.Supported80.ofRaw? raw = some v :=
    (Formats.Supported80.ofRaw?_eq_some_iff raw v).mpr rfl
  have hw : Witness.X87.run? op pc 0 x.approx y.approx = some ⟨v, d.2⟩ := by
    let fields := if d.1.isNaN then Std.Isa.x87.nan e [x.approx.raw.fields, y.approx.raw.fields]
      else Std.X87.encode d.1
    have hf : fields = Std.X87.encode d.1 := by simp [fields, hr, Std.Datum.isNaN]
    have hrun : Witness.X87.run? op pc 0 x.approx y.approx =
        (Formats.Supported80.ofRaw? (.ofFields fields)).bind (fun w => some ⟨w, d.2⟩) := by
      unfold Witness.X87.run?
      rw [(x87_grid hc).1]
      cases op <;> rfl
    rw [hrun, hf, hv]; rfl
  unfold x87?
  rw [hw]
  refine ⟨_, rfl, ?_⟩
  change toValue raw.datum = _
  rw [hraw.2, hr, Formats.datum_fin, nearest_signed hs]

theorem x87_add_mul {x y z : X87Real}
    (hc : (Witness.X87.encoding? pc).map Std.Encoding.fmt = some f)
    (hx : Witness.Finite x a x.actual.out ex) (hy : Witness.Finite y b y.actual.out ey)
    (hz : Witness.Finite z c z.actual.out ez)
    (hm : |b * c| ≤ f.maxFinite)
    (ha : |a + rounded f (b * c)| ≤ f.maxFinite) :
    ∃ p r, x87? .mul pc 0 y z = some p ∧ x87? .add pc 0 x p.value = some r ∧
      Witness.error r.value ≤ ENNReal.ofReal (addMulBudget f a b c z.actual.out ex ey ez) := by
  obtain ⟨p, mul, hp⟩ := x87_deliver .mul y z hc
    (mul_num (Std.X87.encoding .hardware) y.approx.raw.fields z.approx.raw.fields
      hy.approx_eq hz.approx_eq) hm
  obtain ⟨r, add, hr⟩ := x87_deliver .add x p.value hc (add_num hx.approx_eq hp) ha
  exact ⟨p, r, mul, add, error_x87_add_mul hx hy hz mul add hp
    (by simpa only [Rat.cast_mul] using rounded_error hm) hr
    (by simpa only [Rat.cast_add] using rounded_error ha)⟩

end Silmaril.Proofs.Numeric.Approx.Witness
