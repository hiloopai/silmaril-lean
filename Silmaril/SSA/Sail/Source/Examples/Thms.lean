module

public import Silmaril.SSA.Sail.Source.Examples.Defs
public import Silmaril.SSA.Sail.Source.Thms
import Silmaril.Proofs.SSA.Sail.Source.Examples

/-! # Parametric width example and kernel-checked source typing regressions -/

public section

namespace Silmaril.Sail.Source.Examples

open Silmaril.Sail.BitVec (Width)

theorem erase_typedCopyFirst (ρ : Valuation 1) (w : Width) (hn : ρ 0 = (w.val : Int)) :
    (typedCopyFirst ρ w hn).erase = copyFirst :=
  Proofs.SSA.Sail.Source.Examples.erase_typedCopyFirst ρ w hn

/-- Every positive instantiation works, including width one. -/
theorem copyFirst_typed :
    HasTypeUnder [.le (.lit 1) n] [.bits .dec n] copyFirst (.bits .dec (.add (.lit 1) n)) :=
  Proofs.SSA.Sail.Source.Examples.copyFirst_typed

example : check (fun _ => 1) [.bits .dec n] copyFirst (.bits .dec (.lit 2)) = true := by decide

example : check (fun _ => 0) [.bits .dec n] copyFirst (.bits .dec (.lit 1)) = false := by decide

-- One bad instantiation suffices to reject the entire declaration.
example : checkMembers [1, 2, 4, 8, 16] [.bits .dec n] copyFirst
    (.bits .dec (.add (.lit 1) n)) = true := by decide

example : checkMembers [2, 3] [.bits .dec n] copyFirst (.bits .dec (.lit 3)) = false := by decide

/-! Arbitrary starts, singleton integer locals and non-bit vectors. -/

private abbrev up : TyExpr 0 := .vector (.lit 32) (.lit 4) .inc .bool
private abbrev down : TyExpr 0 := .vector (.lit 35) (.lit 4) .dec .bool

example : check Fin.elim0 [up, .atom (.lit 35)] (.index (.var 0) (.var 1)) .bool = true := by
  decide

example : check Fin.elim0 [down] (.slice (.var 0) (.int 34) (.int 32))
    (.vector (.lit 34) (.lit 3) .dec .bool) = true := by decide

example : check Fin.elim0 [up] (.concat (.slice (.var 0) (.int 33) (.int 34)) (.var 0))
    (.vector (.lit 0) (.lit 6) .inc .bool) = true := by decide

example : check Fin.elim0 [up, down] (.concat (.var 0) (.var 1))
    (.vector (.lit 0) (.lit 8) .inc .bool) = false := by decide

example : check Fin.elim0 [up] (.concat (.var 0) (.singleton .inc (.bit true)))
    (.vector (.lit 0) (.lit 5) .inc .bool) = false := by decide

-- A nested vector indexed twice. The outer vector contains entire bitvectors.
example : check Fin.elim0 [.vector (.lit 4) (.lit 2) .inc (.bits .dec (.lit 8))]
    (.index (.index (.var 0) (.int 5)) (.int 7)) .bit = true := by decide

/-! Reversed endpoints, one-past-end, non-integer index and malformed types. -/

example : check Fin.elim0 [up] (.slice (.var 0) (.int 34) (.int 33))
    (.vector (.lit 34) (.lit 1) .inc .bool) = false := by decide

example : check Fin.elim0 [down] (.index (.var 0) (.int 31)) .bool = false := by decide
example : check Fin.elim0 [up] (.index (.var 0) (.int 36)) .bool = false := by decide
example : check Fin.elim0 [up] (.index (.var 0) (.bit true)) .bool = false := by decide

example : check Fin.elim0 [up] (.ascribe (.var 0) down) up = false := by decide

-- Multiplication in an annotation computes a width in ordinary integer arithmetic.
example : check (fun _ => 4) [.bits .dec (.mul (.lit 8) n)]
    (.ascribe (.var 0) (.bits .dec (.lit 32))) (.bits .dec (.lit 32)) = true := by decide

-- Reject even an unused local with a negative nested width.
example : check Fin.elim0 [.vector (.lit 0) (.lit 1) .inc (.bits .inc (.sub (.lit 1) (.lit 2)))]
    (.bool true) .bool = false := by decide

-- Failure to type the term and failure to resolve the annotation do not match.
example : check Fin.elim0 [] (.var 0) (.bits .inc (.lit 0)) = false := by decide

end Silmaril.Sail.Source.Examples
