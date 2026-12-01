module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Defs

/-! # Requests with replies of any finite shape

A shape request is `let r = g(a) in t` for an effectful `g`, where `t` may
inspect the reply `r` at any depth and also use or rebuild it whole.
`ShapeFrag pe Δ g t` says that at every outer shape `s` of the reply type
(`Shape`), the opening `s.open Δ t`, which reads the reply as the shape's
value over fresh atom slots, is in the fragment. It is a checkable
syntactic condition on the source, not an equation: the reply type is
finite, so it has finitely many shapes, and none when it is empty.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Tm)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Every reply-shape opening of the continuation is in the fragment. -/
def ShapeFrag (pe : ε) {n : Nat} (Δ : BoundCtx (Ty α) n) (g : Φ) (t : Tm Empty Φ (n + 1)) : Prop :=
  ∀ s : Shape (instrTrg (τ := Ty α) g), Frag pe (s.extend Δ).2 (s.open Δ t)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
