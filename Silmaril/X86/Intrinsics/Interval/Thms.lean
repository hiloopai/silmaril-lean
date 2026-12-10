module

public import Silmaril.X86.Intrinsics.Interval.Defs
public import Silmaril.X86.Intrinsics.FP.Thms
public import Silmaril.Numeric.Interval.Arithmetic.Thms
public import Silmaril.Numeric.Interval.Reflection.Thms
import Silmaril.Proofs.X86.Intrinsics.Interval.Add

/-! # Scalarizing a packed interval sum including the five IEEE flags -/

public section

namespace Silmaril.X86.Intrinsics.IntervalAdd

open Numeric Numeric.Ieee754

variable {F : Std.Interchange}

theorem decode_encode (p : Slots F) (l u : Binary F) :
    decode p (encode p l u) = .cc l u :=
  Proofs.X86.Intrinsics.IntervalAdd.decode_encode p l u

/-- Equality of the complete flagged result. Finite inputs may overflow. -/
theorem packed_eq_scalar (p : Slots F) {l u v w : Binary F} {ab cd : ℚ × ℚ}
    (hi : Interval.finiteBounds? l u = some ab) (hj : Interval.finiteBounds? v w = some cd) :
    packed p l u v w = scalar l u v w :=
  Proofs.X86.Intrinsics.IntervalAdd.packed_eq_scalar p hi hj

theorem add_eq_scalar (p : Slots F) (i j : Interval F) :
    add p i j = guarded scalar i j :=
  Proofs.X86.Intrinsics.IntervalAdd.add_eq_scalar p i j

theorem add_value (p : Slots F) (i j : Interval F) : (add p i j).value = i.add j :=
  Proofs.X86.Intrinsics.IntervalAdd.add_value p i j

theorem add_mem (p : Slots F) {i j : Interval F} {x y : ℝ}
    (hx : i.Contains x) (hy : j.Contains y) : (add p i j).value.Contains (x + y) := by
  rw [add_value]
  exact Interval.add_mem hx hy

theorem add_mem_ext (p : Slots F) {i j : Interval F} {x y : EReal}
    (hx : i.ContainsExt x) (hy : j.ContainsExt y) (hd : Interval.Op.add.Defined x y) :
    (add p i j).value.ContainsExt (x + y) := by
  rw [add_value]
  exact Interval.binary_mem_ext hx hy hd

/-- Necessary and sufficient checks, including exact output and accumulated status. -/
theorem checked_iff (p : Slots F) (env : Environment) (allMasked daz ftz : Bool)
    (i j k : Interval F) (next : Environment) :
    checked p env allMasked daz ftz i j = some (k, next) ↔
      Supported env allMasked daz ftz ∧ i.add j = k ∧
      env.raiseFlags (guarded scalar i j).flags = next := by
  unfold checked
  split <;> simp_all [← add_eq_scalar p, add_value]

end Silmaril.X86.Intrinsics.IntervalAdd
