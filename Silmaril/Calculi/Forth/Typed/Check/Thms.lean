module

public import Silmaril.Calculi.Forth.Typed.Check.Defs
public import Silmaril.Calculi.Forth.Typed.Thms
import Silmaril.Proofs.Calculi.Forth.Typed.Check
import Silmaril.Proofs.Calculi.Forth.Typed.Shuffle

/-! # Dictionary validation and polymorphic stack operations -/

public section
namespace Silmaril.Calculi.Forth.Typed

variable {A N P T : Type} {S : Spec A P T}

theorem Checker.validate_sound [DecidableEq N] [DecidableEq T] (c : Checker S)
    {decls : Declarations N T} {d : Dictionary A N P} (h : c.validate d decls) :
    DictTyped S (signatures decls) d :=
  Proofs.validate c h

/-- Every stack shuffle allowed on a prefix of sorts realizes that
effect at any additional tail, for any cell interpretation. -/
theorem shuffle_safe {op : StackOp} {i o tail : Shape T} {xs : List A}
    (h : op.apply i = .ok o) (hx : Fits S (i ++ tail) xs) :
    ∃ ys, op.apply xs = .ok ys ∧ Fits S (o ++ tail) ys :=
  Proofs.shuffle h hx

end Silmaril.Calculi.Forth.Typed
