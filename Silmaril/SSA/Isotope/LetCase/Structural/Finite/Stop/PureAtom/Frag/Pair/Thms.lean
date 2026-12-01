module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Pair.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Pair

/-! # A request with a product reply, as LetCase syntax

- `frag_t`, `frag_tSplit`, `frag_tBind`: `t = let (a, b) = fetch(x) in
  case look(a) of inl ⇒ send(b) | inr ⇒ send(a)` is in the fragment by
  `pairReq`; its spelling `r ← fetch(x); let (a, b) = r in …` by `reqSplit`;
  and the spelling with the pair request inside a bound computation by
  `bind` and `Comp.pairReq`. No normal form or equivalence is supplied.
- `complete_t`: `frag_iff` for `t` against any fragment term.
- `split_equal`, `bind_equal`: the three spellings are natively equal
  (`bindPair`; `bindLetPair`, `bindLetCase` and beta).
- `swap_separates` (and `_native`): sending `a` instead of `b` on the `inl`
  branch separates. `fetch` replies `(input 5, input 7)` and the admissible
  choice answers `look(input 5) = inl (input 9)`; one program then sends
  `input 7`, the other `input 5`.
- `whole_equal`, `complete_ret`: a reply returned whole against the reply
  destructured and rebuilt. Both are in the fragment, compiled to a request
  node and a pair request node; completeness compares them through the
  reply eta step of `ctl_iff`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Pair

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := PrOp) false := PairProofs.pureSum

theorem frag_t : Frag (false : Bool) oneAtom t := PairProofs.frag_t
theorem frag_tSplit : Frag (false : Bool) oneAtom tSplit := PairProofs.frag_tSplit
theorem frag_tSwap : Frag (false : Bool) oneAtom tSwap := PairProofs.frag_tSwap
theorem comp_bound : Comp (false : Bool) oneAtom (.base ()) bound := PairProofs.comp_bound
theorem frag_tBind : Frag (false : Bool) oneAtom tBind := PairProofs.frag_tBind
theorem frag_retPair : Frag (false : Bool) oneAtom retPair := PairProofs.frag_retPair
theorem frag_retWhole : Frag (false : Bool) oneAtom retWhole := PairProofs.frag_retWhole

theorem complete_t {u : Tm Empty PrOp 1} (du : Derivation PrOp Γ₀ oneAtom u .unit)
    (hu : Frag (false : Bool) oneAtom u) :
    AbortEquiv false Γ₀ oneAtom t u .unit ↔ ValidAt false dT du :=
  PairProofs.complete_t du hu

theorem split_equal : Equiv false Γ₀ oneAtom t tSplit .unit := PairProofs.split_equal
theorem bind_equal : Equiv false Γ₀ oneAtom tBind t .unit := PairProofs.bind_equal
theorem swap_separates : ¬ ValidAt false dT dSwap := PairProofs.swap_separates
theorem swap_separates_native : ¬ AbortEquiv false Γ₀ oneAtom t tSwap .unit :=
  PairProofs.swap_separates_native

theorem whole_equal : Equiv false Γ₀ oneAtom retWhole retPair pairTy := PairProofs.whole_equal

theorem complete_ret {u : Tm Empty PrOp 1} (du : Derivation PrOp Γ₀ oneAtom u pairTy)
    (hu : Frag (false : Bool) oneAtom u) :
    AbortEquiv false Γ₀ oneAtom retWhole u pairTy ↔ ValidAt false dRetWhole du :=
  PairProofs.complete_ret du hu

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Pair
