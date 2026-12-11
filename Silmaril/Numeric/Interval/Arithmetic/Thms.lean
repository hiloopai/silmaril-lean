module

public import Silmaril.Numeric.Interval.Arithmetic.Defs
public import Silmaril.Numeric.Interval.Thms
import Silmaril.Proofs.Numeric.Interval.Arithmetic.Binary
import Silmaril.Proofs.Numeric.Interval.Arithmetic.Unary

/-! # Enclosures of exact element operations -/

public section

namespace Silmaril.Numeric.Interval

open Ieee754 Approx

variable {F : Std.Interchange} {i j : Interval F} {x y : ℝ}

theorem binary_mem_ext {op : Op} {x y : EReal}
    (hx : i.ContainsExt x) (hy : j.ContainsExt y) (hd : op.Defined x y) :
    (binary op i j).ContainsExt (op.ext x y) :=
  Proofs.Numeric.Interval.Arithmetic.binary_mem_ext hx hy hd

theorem add_mem (hx : i.Contains x) (hy : j.Contains y) : (i.add j).Contains (x + y) :=
  binary_mem_ext (op := .add) hx hy (by simp [Op.Defined])

theorem sub_mem (hx : i.Contains x) (hy : j.Contains y) : (i.sub j).Contains (x - y) :=
  binary_mem_ext (op := .sub) hx hy (by simp [Op.Defined])

theorem mul_mem (hx : i.Contains x) (hy : j.Contains y) : (i.mul j).Contains (x * y) :=
  binary_mem_ext (op := .mul) hx hy (by simp [Op.Defined])

theorem div_mem (hx : i.Contains x) (hy : j.Contains y) (hn : y ≠ 0) :
    (i.div j).Contains (x / y) :=
  binary_mem_ext (op := .div) hx hy (by simp [Op.Defined, hn])

theorem square_mem (hx : i.Contains x) : i.square.Contains (x * x) :=
  Proofs.Numeric.Interval.Arithmetic.square_mem hx

theorem square_mem_ext {x : EReal} (hx : i.ContainsExt x) : i.square.ContainsExt (x * x) :=
  Proofs.Numeric.Interval.Arithmetic.square_mem_ext hx

theorem sqrt_top (hx : i.ContainsExt ⊤) : i.sqrt.ContainsExt ⊤ :=
  Proofs.Numeric.Interval.Arithmetic.sqrt_top hx

theorem sqrt_mem (hx : i.Contains x) (hn : 0 ≤ x) : i.sqrt.Contains (Real.sqrt x) :=
  Proofs.Numeric.Interval.Arithmetic.sqrt_mem hx hn

/-- Round a stored ball outwards, then enclose the exact square of every member. -/
theorem square_ofBall_mem (F : Std.Interchange) {C R : Type*}
    [GeneralView C] [GeneralExactView C ℚ] [GeneralView R] [GeneralExactView R ℚ]
    {b : Ball C R} {q : Ball ℚ ℚ} (hq : b.toRat? = some q) (hx : Value.finite x ∈ enclose b) :
    (ofBall F b).square.Contains (x * x) :=
  square_mem (ofBall_mem F hq hx)

end Silmaril.Numeric.Interval
