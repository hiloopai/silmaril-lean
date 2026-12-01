module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed.Example

/-! # A repeated lookup after a lookup on the payload

`find : atom → atom + unit` is pure. Every program is
`case find(x) of inl a ⇒ … | inr u ⇒ …`.

- `complete`: `sumCase_mixed_iff` for a left list containing `find(a)` and
  then the exact repeat `find(x)`, against `find(a)` alone, with any
  product-calling bodies.
- `repeat_equiv`: returning both answers (`find(a)`'s and the repeat's) is
  natively equal to returning `find(a)`'s answer with `inl a`.
- `repeat_right_equiv`: a repeat in the right branch is natively `inr u`.
- `both_ne_twice`: returning both answers is separated from returning
  `find(a)`'s answer twice.
  - The admissible choice is `find(input 0) = inl (input 5)` and
    `find(input 5) = inl (input 6)`, used for the whole run.
  - The repeat gets the prefix's answer `inl (input 5)` at the same key, while
    `find(a)` gets `inl (input 6)`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed.Example

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)
open AdaptiveAlias.Example

theorem complete {b : Tm Empty FindOp 4} {b' : Tm Empty FindOp 3}
    (d : Derivation FindOp Γ₀ bothCtx b pairTy) (d' : Derivation FindOp Γ₀ leftCtx b' pairTy)
    (hb : ProdCalls (α := Unit) false b) (hb' : ProdCalls (α := Unit) false b') :
    AbortEquiv false Γ₀ oneAtom
        (.case (.op .find (input.term (Φ := FindOp))) (bindQueries findBoth b)
          (bindQueries noRight rightPair))
        (.case (.op .find (input.term (Φ := FindOp))) (bindQueries findPayload b')
          (bindQueries noRight rightPair)) pairTy ↔
      ValidAt false
        (.case (opDerivation find_trg input.derivation) (bindDerivation findBoth d)
          (bindDerivation noRight rightPairDerivation))
        (.case (opDerivation find_trg input.derivation) (bindDerivation findPayload d')
          (bindDerivation noRight rightPairDerivation)) :=
  sumCase_mixed_iff ExampleProofs.pureSum ExampleProofs.find_pure find_trg input findBoth findPayload
    noRight noRight (fun i => by cases i using Fin.cases <;> exact ⟨ExampleProofs.find_pure, id⟩)
    (fun _ => ⟨ExampleProofs.find_pure, id⟩) (fun i => i.elim0) (fun i => i.elim0) d d'
    rightPairDerivation rightPairDerivation hb hb' ⟨trivial, trivial⟩ ⟨trivial, trivial⟩

theorem repeat_equiv :
    AbortEquiv false Γ₀ oneAtom
      (.case (.op .find (input.term (Φ := FindOp))) (bindQueries findBoth returnBoth) rightPair)
      (.case (.op .find (input.term (Φ := FindOp))) (bindQueries findPayload returnWithPayload)
        rightPair) pairTy :=
  ExampleProofs.repeat_equiv

theorem repeat_right_equiv :
    AbortEquiv false Γ₀ oneAtom
      (.case (.op .find (input.term (Φ := FindOp))) (.inl (.bv 0)) (bindQueries findRight (.bv 0)))
      (.case (.op .find (input.term (Φ := FindOp))) (.inl (.bv 0))
        (bindQueries noRight (.inr (.bv 0)))) ansTy :=
  ExampleProofs.repeat_right_equiv

theorem both_ne_twice :
    ¬ ValidAt false (.case (opDerivation find_trg input.derivation)
        (bindDerivation findBoth returnBothDerivation) rightPairDerivation)
      (.case (opDerivation find_trg input.derivation)
        (bindDerivation findBoth returnFirstTwiceDerivation) rightPairDerivation) :=
  ExampleProofs.both_ne_twice

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixed.Example
