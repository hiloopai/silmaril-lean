module

public import Silmaril.X86.Intrinsics.Special.Defs
public import Silmaril.X86.Intrinsics.FP.Thms
import Silmaril.Proofs.X86.Intrinsics.Special.Basic

public section

namespace Silmaril.X86.Intrinsics.FP

open Numeric.Ieee754

variable {bits : Nat} {F : Std.Interchange} (p : FP bits F) (imm : BitVec 8)
  (x y : BitVec bits) (i : p.Index)

theorem read_transform (op : Transform) (rc : RoundingMode) :
    p.read (p.transform op imm (.supplied rc) x y).value i =
      (op.eval imm rc (p.read x i) (p.read y i)).value :=
  p.read_pack _ i

theorem fixup_flags (table : BitVec bits) :
    (p.fixup imm x y table).flags i = Special.fixFlags imm (Special.token (p.read y i)) := rfl

theorem fixup_value_independent (other : BitVec 8) (table : BitVec bits) :
    (p.fixup imm x y table).value = (p.fixup other x y table).value := rfl

theorem range_signaling_left (a b : Binary F) (h : a.datum.isSignaling = true) :
    Special.range imm a b = Special.quiet a := by simp [Special.range, h]

/-- Within the supported exponent bound no clamping occurs. -/
theorem scale_finite (rc : RoundingMode) (a b : Binary F) (s : Bool) (mag : ℚ)
    (h : b.datum = .fin s mag) (ha : a.datum.isNaN = false)
    (n : Int) (hn : ⌊if s then -mag else mag⌋ = n) (lo : -4096 ≤ n) (hi : n ≤ 4096) :
    Special.scale rc a b = a.scaleBWith rc n := by
  simp [Special.scale, h, ha, hn, max_eq_right lo, min_eq_right hi]

/-- Clipping preserves the encoded result and all five flags for every integer exponent. -/
theorem scale_clip (hF : F = .binary16 ∨ F = .binary32 ∨ F = .binary64)
    (rc : RoundingMode) (a : Binary F) (n : ℤ) :
    a.scaleBWith rc (max (-4096) (min 4096 n)) = a.scaleBWith rc n :=
  Proofs.X86.Intrinsics.Special.scale_clip hF rc a n

/-- The scaling exponent can be arbitrarily large. NaN payload selection
for the first source is separate from the IEEE scaling rule. -/
theorem scale_finite_exponent (hF : F = .binary16 ∨ F = .binary32 ∨ F = .binary64)
    (rc : RoundingMode) (a b : Binary F) (s : Bool) (mag : ℚ)
    (h : b.datum = .fin s mag) (ha : a.datum.isNaN = false) :
    Special.scale rc a b = a.scaleBWith rc ⌊if s then -mag else mag⌋ := by
  simp only [Special.scale, h, ha, Bool.false_eq_true, ↓reduceIte, scale_clip hF]

end Silmaril.X86.Intrinsics.FP
