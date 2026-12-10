module

public import Silmaril.Numeric.Unum.TypeI.Binary.Defs
import Silmaril.Proofs.Numeric.Unum.TypeI.Binary.Embedding
import Silmaril.Numeric.Approx.Core.Thms

/-! # Capacity, class preservation and singleton extraction -/

public section

namespace Silmaril.Numeric.Unum.TypeI

open Ieee754.Std Approx

/-- Componentwise smallest environment for copying these widths. -/
theorem Env.fits_iff (E : Env) (F : Interchange) :
    E.fits F ↔ (forFormat F).es ≤ E.es ∧ (forFormat F).fs ≤ E.fs := by
  simp only [fits, forFormat, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

namespace Word

variable {E : Env} {F : Interchange} (h : E.fits F) (x : Ieee754.Binary F)

/-- Normal, subnormal and zero encodings retain their widths and all three fields. -/
theorem fields_ofBinary (he : x.fields.exp ≠ F.expMax) :
    let y := ofBinary h x
    y.w = F.w ∧ y.t = F.t ∧ y.sign = x.fields.sign ∧
      y.exp = x.fields.exp ∧ y.frac = x.fields.frac ∧ y.ubit = false := by
  simp [ofBinary, he]

theorem ofBinary_spec : (ofBinary h x).Represents x.datum :=
  Proofs.Numeric.Unum.TypeI.Binary.ofBinary_spec h x

/-- Equal translations imply equal data, including the zero sign and NaN class. -/
theorem ofBinary_reflects_datum_eq (y : Ieee754.Binary F) (heq : ofBinary h x = ofBinary h y) :
    x.datum = y.datum := by
  have hx := heq ▸ ofBinary_spec h x
  have hy := ofBinary_spec h y
  cases a : x.datum <;> cases b : y.datum <;> simp_all [Represents]

/-- All IEEE encodings give singletons. Only NaN class survives in the word,
and even that distinction disappears in the shared unordered observation. -/
theorem enclose_ofBinary :
    enclose (ofBinary h x) = {match x.datum with
      | .fin s m => toValue (signed s m)
      | .inf s => if s then Value.negInf else Value.posInf
      | .nan _ => .nan} :=
  Proofs.Numeric.Unum.TypeI.Binary.enclose_ofBinary h x

theorem isPoint_ofBinary : IsPoint (ofBinary h x) := ⟨_, enclose_ofBinary h x⟩

theorem point_ofBinary :
    point (ofBinary h x) (isPoint_ofBinary h x) = match x.datum with
      | .fin s m => toValue (signed s m)
      | .inf s => if s then Value.negInf else Value.posInf
      | .nan _ => .nan :=
  Set.singleton_injective ((enclose_eq_singleton _ _).symm.trans (enclose_ofBinary h x))

/-- For same-sign adjacent finite IEEE magnitudes, setting the ubit gives precisely
the open interval between their values. The second case carries out of the fraction. -/
theorem enclose_adjacent (y : Ieee754.Binary F)
    {s : Bool} {a b : ℚ} (hx : x.datum = .fin s a) (hy : y.datum = .fin s b)
    (next : (y.fields.exp = x.fields.exp ∧ y.fields.frac = x.fields.frac + 1) ∨
      (x.fields.frac + 1 = 2 ^ F.t ∧ y.fields.exp = x.fields.exp + 1 ∧ y.fields.frac = 0)) :
    enclose {ofBinary h x with ubit := true} =
      Value.finite '' (if s then Set.Ioo (-(b : ℝ)) (-(a : ℝ)) else Set.Ioo (a : ℝ) (b : ℝ)) :=
  Proofs.Numeric.Unum.TypeI.Binary.enclose_adjacent h x y hx hy next

end Word
end Silmaril.Numeric.Unum.TypeI
