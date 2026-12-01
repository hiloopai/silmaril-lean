module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Exchange.Defs

/-! # Opening compound input slots

`OpenPair pe Γ C t u` is a syntax-directed witness for comparing two source
terms over a context with compound slots. Either both terms are `ShapeSrc`
witnesses over `Γ`, or a chosen slot `k` that is not an atom is exchanged to
the newest position (`exchangeFun`, `removeSlot`) and both terms are compared
again at every shape of that slot (`Shape.open`). Each opening replaces the
slot by the atoms of its shape, so the number of compound slots goes down;
a slot of a type without shapes (containing an unavoidable `empty`) needs no
further witness.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (HasType Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Two source terms, compared after opening compound slots. -/
inductive OpenPair (pe : ε) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Tm Empty Φ n → Tm Empty Φ n → Prop where
  | base {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} {t u : Tm Empty Φ n} :
      ShapeSrc pe Γ C t → ShapeSrc pe Γ C u → OpenPair pe Γ C t u
  | slot {n : Nat} {Γ : BoundCtx (Ty α) (n + 1)} {C : Ty α} {t u : Tm Empty Φ (n + 1)} (k : Fin (n + 1)) :
      isAtom (Γ.get k) = false → HasType Φ Γ₀ Γ t C → HasType Φ Γ₀ Γ u C →
      (∀ s : Shape (Γ.get k), OpenPair pe (s.extend (removeSlot Γ k)).2 C
        (s.open (removeSlot Γ k) (t.rename (exchangeFun Γ k)))
        (s.open (removeSlot Γ k) (u.rename (exchangeFun Γ k)))) →
      OpenPair pe Γ C t u

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
