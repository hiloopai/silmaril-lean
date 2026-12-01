module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Sum.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Sum

/-! # A request with a sum reply, as LetCase syntax

- `frag_t`, `frag_tReq`, `frag_tBind`: `t = case poll(x) of inl a ⇒ (case
  look(a) of inl ⇒ send(a) | inr ⇒ ()) | inr b ⇒ send(b)` is in the
  fragment by `sumReq`; its spelling `r ← poll(x); case r of …` by
  `reqCase`; a bound computation inspecting the reply by `Comp.sumReq`. No
  normal form or equivalence is supplied.
- `complete_t`, `complete_s`, `complete_ret`: `frag_iff` for `t`, for `s`
  and for the whole reply `r ← poll(x); r`, against any fragment term.
- `split_equal`, `bind_equal`, `whole_equal`: native equalities across
  spellings (`bindCase`; `bindLetCase` and beta; `letEta` and `caseEta`).
  `whole_equal` compares the whole reply with its inspection rebuilt, the
  pair compiled to a request node and a sum request node.
- `left_separates`, `right_separates` (and `_native`): changing what one
  branch sends separates, at the reachable tagged reply of that branch:
  `inl (input 5)` with `look(input 5) = inl`, and `inr (input 7)`.
- `empty_equal`: `stop : atom → atom + empty`; the two programs differ only
  on the empty branch and are natively equal: only the unreachable
  continuation collapses. `request_observed` (and `_native`): dropping the
  request `stop(x)` still separates.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Sum

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := SmOp) false := SumProofs.pureSum

theorem frag_t : Frag (false : Bool) oneAtom t := SumProofs.frag_t
theorem frag_tReq : Frag (false : Bool) oneAtom tReq := SumProofs.frag_tReq
theorem frag_tL : Frag (false : Bool) oneAtom tL := SumProofs.frag_tL
theorem frag_tR : Frag (false : Bool) oneAtom tR := SumProofs.frag_tR
theorem comp_bound : Comp (false : Bool) oneAtom (.base ()) bound := SumProofs.comp_bound
theorem frag_tBind : Frag (false : Bool) oneAtom tBind := SumProofs.frag_tBind
theorem frag_s : Frag (false : Bool) oneAtom s := SumProofs.frag_s
theorem frag_s' : Frag (false : Bool) oneAtom s' := SumProofs.frag_s'
theorem frag_sNo : Frag (false : Bool) oneAtom sNo := SumProofs.frag_sNo
theorem frag_retWhole : Frag (false : Bool) oneAtom retWhole := SumProofs.frag_retWhole
theorem frag_retSplit : Frag (false : Bool) oneAtom retSplit := SumProofs.frag_retSplit

theorem complete_t {u : Tm Empty SmOp 1} (du : Derivation SmOp Γ₀ oneAtom u .unit)
    (hu : Frag (false : Bool) oneAtom u) :
    AbortEquiv false Γ₀ oneAtom t u .unit ↔ ValidAt false dT du :=
  SumProofs.complete_t du hu

theorem complete_s {u : Tm Empty SmOp 1} (du : Derivation SmOp Γ₀ oneAtom u .unit)
    (hu : Frag (false : Bool) oneAtom u) :
    AbortEquiv false Γ₀ oneAtom s u .unit ↔ ValidAt false dS du :=
  SumProofs.complete_s du hu

theorem complete_ret {u : Tm Empty SmOp 1} (du : Derivation SmOp Γ₀ oneAtom u sumTy)
    (hu : Frag (false : Bool) oneAtom u) :
    AbortEquiv false Γ₀ oneAtom retWhole u sumTy ↔ ValidAt false dRetWhole du :=
  SumProofs.complete_ret du hu

theorem split_equal : Equiv false Γ₀ oneAtom t tReq .unit := SumProofs.split_equal
theorem bind_equal : Equiv false Γ₀ oneAtom tBind nBind .unit := SumProofs.bind_equal
theorem whole_equal : Equiv false Γ₀ oneAtom retWhole retSplit sumTy := SumProofs.whole_equal
theorem empty_equal : AbortEquiv false Γ₀ oneAtom s s' .unit := SumProofs.empty_equal

theorem left_separates : ¬ ValidAt false dT dTL := SumProofs.left_separates
theorem right_separates : ¬ ValidAt false dT dTR := SumProofs.right_separates
theorem request_observed : ¬ ValidAt false dS dSNo := SumProofs.request_observed
theorem left_separates_native : ¬ AbortEquiv false Γ₀ oneAtom t tL .unit :=
  SumProofs.left_separates_native
theorem right_separates_native : ¬ AbortEquiv false Γ₀ oneAtom t tR .unit :=
  SumProofs.right_separates_native
theorem request_observed_native : ¬ AbortEquiv false Γ₀ oneAtom s sNo .unit :=
  SumProofs.request_observed_native

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Sum
