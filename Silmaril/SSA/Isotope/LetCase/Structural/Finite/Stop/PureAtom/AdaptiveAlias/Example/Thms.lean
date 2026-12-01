module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Example

/-! # Looking up again with the same operator

- `complete`: `sumCase_keys_iff` for `case find(x) of inl a ⇒ (b ← find(a); …)`.
  The second lookup reuses `find` on the payload.
- `second_ne_first`: sending the payload of `find(a)` is separated from
  sending `a`. The admissible choice where `find(input 0)` finds `input 5`
  and `find(input 5)` finds `input 6` is used for the whole run. The two keys
  alias only where the payload equals the input, which this separated input
  avoids.
- `again_equiv` and `again_valid`: repeating `find(x)` exactly inside its own
  left branch, and sending what it finds, is natively equal to sending the
  first payload.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem complete {b b' : Tm Empty FindOp 3}
    (d : Derivation FindOp Γ₀ leftCtx b .unit) (d' : Derivation FindOp Γ₀ leftCtx b' .unit)
    (hb : ProdCalls (α := Unit) false b) (hb' : ProdCalls (α := Unit) false b') :
    AbortEquiv false Γ₀ oneAtom
        (.case (.op .find (input.term (Φ := FindOp))) (bindQueries findPayload b)
          (bindQueries noQueries .unit))
        (.case (.op .find (input.term (Φ := FindOp))) (bindQueries findPayload b')
          (bindQueries noQueries .unit)) .unit ↔
      ValidAt false (lookupDerivation d) (lookupDerivation d') :=
  sumCase_keys_iff ExampleProofs.pureSum ExampleProofs.find_pure find_trg input findPayload
    findPayload noQueries noQueries
    (fun i => ⟨by cases i using Fin.cases with
      | zero => exact ExampleProofs.payload_key_ne
      | succ j => exact j.elim0, ExampleProofs.find_pure, id⟩)
    (fun i => ⟨by cases i using Fin.cases with
      | zero => exact ExampleProofs.payload_key_ne
      | succ j => exact j.elim0, ExampleProofs.find_pure, id⟩)
    (fun i => i.elim0) (fun i => i.elim0) d d' .unit .unit hb hb' trivial trivial

theorem second_ne_first :
    ¬ ValidAt false (lookupDerivation sendSecondDerivation) (lookupDerivation sendFirstDerivation) :=
  ExampleProofs.second_ne_first

theorem again_equiv : AbortEquiv false Γ₀ oneAtom findAgain sendOnce .unit :=
  ExampleProofs.again_equiv

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Example
