module

public import Silmaril.Numeric.Approx.Complex.Bounds.Defs

/-! Distinct component and complex-infinity observations. -/

@[expose] public section

namespace Silmaril.Numeric.Approx.Rect

open Ieee754

/-- Infinity has no direction. The unordered case lies outside the sphere. -/
inductive Sphere (α : Type*) where
  | finite (z : Rect α)
  | infinity
  | nan
  deriving DecidableEq, Repr

variable {α κ : Type*} {F : Std.Interchange}

def infiniteAxis : General κ → Bool
  | .num none | .num (some none) => true
  | _ => false

/-- C11 G.3 gives infinity priority even when the other component is NaN. -/
def classify (z : Rect (General κ)) : Sphere κ :=
  if infiniteAxis z.re || infiniteAxis z.im then .infinity
  else match z.finitePair? with
    | some x => .finite x
    | none => .nan

def sphere [GeneralView α] [GeneralExactView α ℚ] (z : Rect α) : Sphere ℚ :=
  (z.map (toGeneralExact (κ := ℚ))).classify

/-- G.5.1 infinity properties, with exact finite values and an unordered
result for undefined cases. This observation specifies no bits or flags. -/
def Sphere.mul : Sphere ℚ → Sphere ℚ → Sphere ℚ
  | .finite a, .finite b => .finite (a.mul b)
  | .infinity, .finite a | .finite a, .infinity => if a = 0 then .nan else .infinity
  | .infinity, .infinity => .infinity
  | _, _ => .nan

def Sphere.div : Sphere ℚ → Sphere ℚ → Sphere ℚ
  | .finite a, .finite b =>
    if b = 0 then (if a = 0 then .nan else .infinity)
    else .finite (scale b.normSq⁻¹ (a.mul b.conj))
  | .infinity, .finite _ => .infinity
  | .finite _, .infinity => .finite 0
  | _, _ => .nan

/-- Round finite results once per component and observe any final overflow. -/
def Sphere.round (F : Std.Interchange) (m : RoundingMode) : Sphere ℚ → Sphere ℚ
  | .finite q => ((q.roundWith F m).map Result.value).sphere
  | .infinity => .infinity
  | .nan => .nan

/-- Straight-line scalar IEEE operations, nearest-even, no contraction. -/
def scalarMul (z w : Rect (Binary F)) : Rect (Binary F) :=
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def scalarDiv (z w : Rect (Binary F)) : Rect (Binary F) :=
  let d := w.re * w.re + w.im * w.im
  ⟨(z.re * w.re + z.im * w.im) / d, (z.im * w.re - z.re * w.im) / d⟩

/-- The four cross products fit without rounding. -/
structure MulFits (F : Std.Interchange) (a b : Rect ℚ) : Prop where
  rr : (Formats.Floating.binary F.fmt).Contains (a.re * b.re)
  ii : (Formats.Floating.binary F.fmt).Contains (a.im * b.im)
  ri : (Formats.Floating.binary F.fmt).Contains (a.re * b.im)
  ir : (Formats.Floating.binary F.fmt).Contains (a.im * b.re)

/-- All intermediates of the unscaled division formula fit. -/
structure DivFits (F : Std.Interchange) (a b : Rect ℚ) : Prop extends MulFits F a b where
  reSq : (Formats.Floating.binary F.fmt).Contains (b.re * b.re)
  imSq : (Formats.Floating.binary F.fmt).Contains (b.im * b.im)
  denom : (Formats.Floating.binary F.fmt).Contains b.normSq
  reNum : (Formats.Floating.binary F.fmt).Contains (a.re * b.re + a.im * b.im)
  imNum : (Formats.Floating.binary F.fmt).Contains (a.im * b.re - a.re * b.im)

def signedZero (F : Std.Interchange) (s : Bool) : Binary F :=
  Binary.ofFields F ⟨s, 0, 0⟩

def positiveInf (F : Std.Interchange) : Binary F :=
  (Binary.deliver F .nearestTiesToEven (.inf false false)).value

/-- C11 §7.3.9.5. Use the stored imaginary sign even for a signed NaN. -/
def cproj (z : Rect (Binary F)) : Rect (Binary F) :=
  if z.sphere = .infinity then ⟨positiveInf F, signedZero F z.im.fields.sign⟩ else z

/-- Mathematical boundary values of the principal square root on the negative
real axis. The lower lip corresponds to a negative imaginary zero. -/
noncomputable def cutRoot (a : ℝ) (lower : Bool) : ℂ :=
  ⟨0, if lower then -Real.sqrt a else Real.sqrt a⟩

/-- Real-axis restriction of C11 G.6.4.2. The magnitude is rounded by
the packed nearest-even square root. Both zero signs at the origin matter. -/
def axisSqrt? (z : Rect (Binary F)) : Option (Rect (Binary F)) :=
  match z.re.datum, z.im.datum with
  | .fin neg a, .fin lower b =>
    if b ≠ 0 then none
    else if a = 0 then some ⟨signedZero F false, signedZero F lower⟩
    else if neg then
      let r := Binary.sqrt (-z.re)
      some ⟨signedZero F false, if lower then -r else r⟩
    else some ⟨Binary.sqrt z.re, signedZero F lower⟩
  | _, _ => none

end Silmaril.Numeric.Approx.Rect
