module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum.Example

/-! # Looking up the payload of a lookup

The program is `case find(x) of inl a ⇒ (b ← look(a); …) | inr _ ⇒ ()`.
`look` is keyed on `find`'s payload.

- `complete`: `sumCase_lists_iff` for this shape, with any product-calling
  bodies.
- `looked_ne_found`: sending `look`'s payload `b` is separated from sending
  `find`'s payload `a`. Take the admissible choice where `find(input 0)`
  finds `input 5` and `look(input 5)` finds `input 6`; the two programs then
  send different atoms.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem complete {b b' : Tm Empty LookOp 3}
    (d : Derivation LookOp Γ₀ leftCtx b .unit) (d' : Derivation LookOp Γ₀ leftCtx b' .unit)
    (hb : ProdCalls (α := Unit) false b) (hb' : ProdCalls (α := Unit) false b') :
    AbortEquiv false Γ₀ oneAtom
        (.case (.op .find (input.term (Φ := LookOp))) (bindQueries lookPayload b)
          (bindQueries noQueries .unit))
        (.case (.op .find (input.term (Φ := LookOp))) (bindQueries lookPayload b')
          (bindQueries noQueries .unit)) .unit ↔
      ValidAt false
        (.case (opDerivation find_trg input.derivation) (bindDerivation lookPayload d)
          (bindDerivation noQueries .unit))
        (.case (opDerivation find_trg input.derivation) (bindDerivation lookPayload d')
          (bindDerivation noQueries .unit)) :=
  sumCase_lists_iff ExampleProofs.pureSum ExampleProofs.find_pure find_trg input lookPayload
    lookPayload noQueries noQueries (fun _ => ExampleProofs.look_good)
    (fun _ => ExampleProofs.look_good) (fun i => i.elim0) (fun i => i.elim0) d d' .unit .unit
    hb hb' trivial trivial

theorem looked_ne_found :
    ¬ ValidAt false (lookupDerivation sendLookedDerivation) (lookupDerivation sendFoundDerivation) :=
  ExampleProofs.looked_ne_found

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveSum.Example
