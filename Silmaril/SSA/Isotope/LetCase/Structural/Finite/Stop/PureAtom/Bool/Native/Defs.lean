module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Defs

/-! # Boolean query trees with effectful leaves

A native leaf is a typed term that calls no declared-pure primitive
(`Stop.Pure.NoPure`). It may perform requests and continue on their replies.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- A typed leaf calling no declared-pure primitive. -/
structure NativeLeaf (Φ : Type) [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε) {n : Nat}
    (Δ : BoundCtx (Ty α) n) (A : Ty α) where
  term : Tm Empty Φ n
  derivation : Derivation Φ Γ₀ Δ term A
  noPure : Stop.Pure.NoPure pe term

variable {pe : ε} {n k : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}

/-- The raw tree of native leaves. -/
def leafRaw (f : Fin k → Φ) (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i)))
    (T : QTree k (NativeLeaf Φ pe Δ A)) : Tm Empty Φ n :=
  (T.map (fun v => v.term)).raw (queryTerm f arg)

def leafRawDerivation (f : Fin k → Φ) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i))) :
    (T : QTree k (NativeLeaf Φ pe Δ A)) → Derivation Φ Γ₀ Δ (leafRaw f arg T) A
  | .leaf v => v.derivation
  | .node i l r => .case (queryDerivation f htrg arg i)
      ((leafRawDerivation f htrg arg l).rename (BoundCtx.Renaming.succ Δ .unit))
      ((leafRawDerivation f htrg arg r).rename (BoundCtx.Renaming.succ Δ .unit))

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool
