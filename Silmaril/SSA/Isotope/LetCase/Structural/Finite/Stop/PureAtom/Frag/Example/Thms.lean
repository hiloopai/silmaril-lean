module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Example

/-! # A payload-dependent key, as LetCase syntax

- `frag_tRelay`: `t₁` and `t₂` are in the fragment. The key `look(a)` uses
  the payload `a` of the enclosing `find(x)` case in the same segment, and
  the request uses the payload of `look(a)`.
- `complete₁₂`: `frag_iff` on the two terms.
- `t₃_equal`: `let y = x in …` is natively `t₁`.
- `payload_separates`, `payload_separates_native`: relaying the payload `c`
  of `look(a)` is separated from relaying `a`. The admissible choice is
  `find(input 0) = inl (input 5)`, `look(input 5) = inl (input 9)`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Example

open LocallyNameless (AbortEquiv Derivation Equiv Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt)

theorem pureSum : PureSum (α := Unit) (Φ := FgOp) false := ExampleProofs.pureSum

theorem frag_tRelay (j : Fin 3) (hj : c2.get j = .base ()) : Frag (false : Bool) oneAtom (tRelay j) :=
  ExampleProofs.frag_tRelay j hj

theorem frag_t₃ : Frag (false : Bool) oneAtom t₃ := ExampleProofs.frag_t₃

theorem complete₁₂ : AbortEquiv false Γ₀ oneAtom t₁ t₂ .unit ↔ ValidAt false d₁ d₂ :=
  ExampleProofs.complete₁₂

theorem t₃_equal : Equiv false Γ₀ oneAtom t₃ t₁ .unit := ExampleProofs.t₃_equal

theorem payload_separates : ¬ ValidAt false d₁ d₂ := ExampleProofs.payload_separates

theorem payload_separates_native : ¬ AbortEquiv false Γ₀ oneAtom t₁ t₂ .unit :=
  ExampleProofs.payload_separates_native

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Example
