module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Bind.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Bind

/-! # A let-bound case with a request, as LetCase syntax

- `frag_t`: `t = let y = (case find(x) of inl a ⇒ (r ← relay(a); r) | inr ⇒ x)
  in send(y)` is in the fragment by `bind`. No normal form is supplied.
- `complete_t`: `frag_iff` for `t` against any fragment term.
- `t_equal`, `t_valid`: `t` is natively, hence validly, its normal form `n`.
  On `inl a` it relays `a`, then sends the reply; on `inr` it sends `x`.
- `t_arg_separates`, `t_order_separates` (and `_native`): sending `a`
  instead of the reply, or sending `a` before relaying it, separates. The
  admissible choice is `find(input 0) = inl (input 5)`; the reply is
  `input 7`.
- `frag_tInl`, `frag_tPair`: a case on a statically built injection and a
  `let₂` of a pair literal are in the fragment.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Bind

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := BdOp) false := BindProofs.pureSum

theorem comp_bound : Comp (false : Bool) oneAtom (.base ()) bound := BindProofs.comp_bound
theorem frag_t : Frag (false : Bool) oneAtom t := BindProofs.frag_t
theorem frag_tInl : Frag (false : Bool) oneAtom tInl := BindProofs.frag_tInl
theorem frag_tPair : Frag (false : Bool) oneAtom tPair := BindProofs.frag_tPair

theorem complete_t {u : Tm Empty BdOp 1} (du : Derivation BdOp Γ₀ oneAtom u .unit)
    (hu : Frag (false : Bool) oneAtom u) :
    AbortEquiv false Γ₀ oneAtom t u .unit ↔ ValidAt false dT du :=
  BindProofs.complete_t du hu

theorem t_equal : Equiv false Γ₀ oneAtom t n .unit := BindProofs.t_equal
theorem t_valid : ValidAt false dT dN := BindProofs.t_valid
theorem t_arg_separates : ¬ ValidAt false dT dArg := BindProofs.t_arg_separates
theorem t_order_separates : ¬ ValidAt false dT dOrd := BindProofs.t_order_separates
theorem t_arg_separates_native : ¬ AbortEquiv false Γ₀ oneAtom t nArg .unit :=
  BindProofs.t_arg_separates_native
theorem t_order_separates_native : ¬ AbortEquiv false Γ₀ oneAtom t nOrd .unit :=
  BindProofs.t_order_separates_native

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Bind
