module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Wrapping
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Forward
import Silmaril.Proofs.Logic.Lem.Numeric.Source.Whole.Opening

/-! # Recover the position and context of the original numeric operand -/

public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole
open Elaboration (Namespace Frame annotate curry bindingRhs)
open Surface (ExprNode)
variable {F : Core.Fragment} {s : Signature} {ls : Locals s} {a k : s.params.Ty}
  {ns : Namespace} {raw e : ExprNode}

variable {gs : Resolution F s} {t : Expr F s.scheme.ranges (ctx ls) a} {w : Frame}

theorem Outer.binding {b name rhs} (h : bindingRhs b = some (name, rhs)) : Outer b.body.val rhs.val :=
  Proofs.outer h

/-- Opening preserves the exact symbolic expression, including the
reference substitutions in the operand. -/
theorem open_body_eq (h : LowersIn gs ls e t k) (outer : Outer raw e) :
    ∃ (u : OpenTerm F s) (j : s.params.Ty) (hdr : Header gs.ns raw u.locals u.type ls e a),
      LowersIn gs u.locals raw u.term j ∧ hdr.wrap u.term = t ∧ hdr.Agrees (u := u) t :=
  Proofs.open_body_eq h outer

/-- The checked function encloses a lowering for the exact expression
written after the equal sign. -/
theorem open_body (h : LowersIn gs ls e t k) (outer : Outer raw e) :
    ∃ (u : OpenTerm F s) (j : s.params.Ty) (hdr : Header gs.ns raw u.locals u.type ls e a),
      LowersIn gs u.locals raw u.term j ∧ hdr.Agrees (u := u) t :=
  Proofs.open_body h outer

/-- Recover free header arguments even when an unsigned forward
was contracted to a single family reference. -/
theorem has_prefix {b name rhs} (eq : bindingRhs b = some (name, rhs)) (u : Adapter.Forward w ns rhs.val s) :
    Nonempty (Prefix u (parameters b) b.body.val) :=
  Proofs.has_prefix eq u

end Silmaril.Logic.Lem.Numeric.Source.Whole
