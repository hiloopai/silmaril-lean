module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Defs

/-! # Loops that make exactly one visible request per step

`oneStep req K x` is a loop step in the finite-history monad `CObs` that
makes the single visible request `req x` and then continues purely. Its
completed event determines the result `K x e`: `inl b` exits with `b`,
`inr t` continues at state `t`. `K` is keyed by the completed event, so
continuations of different states can be compared without casts.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CObs CCall CEvent pending)

variable {α Φ : Type} [HasTy Φ (Ty α)] {B S : Type}

/-- One visible request, then a pure continuation keyed by the completed event. -/
noncomputable def oneStep (req : S → CCall α Φ) (K : S → CEvent α Φ → B ⊕ S) (x : S) : CObs α Φ (B ⊕ S) :=
  pending (req x).generator (req x).argument >>= fun y => pure (K x ⟨(req x).generator, (req x).argument, y⟩)

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
