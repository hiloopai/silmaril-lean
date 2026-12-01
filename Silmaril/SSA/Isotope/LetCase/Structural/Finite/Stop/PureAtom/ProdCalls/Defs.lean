module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Native.Defs

/-! # Terms whose declared-pure calls have product-generated results

The signature may declare pure primitives with sum results.
- `ProdCalls pe t`: every declared-pure call occurring in `t` has a result
  generated from atoms, unit and products. This is a condition on the term,
  not on the signature.
- `restrictEff pe`: an auxiliary purity instance in which a primitive is pure
  exactly when it is declared pure at `pe` and its result is
  product-generated. The signature-wide product condition holds for it by
  construction.
- `ProdLeaf`: a typed leaf satisfying `ProdCalls`. It may call pure product
  primitives and perform requests.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Every declared-pure call in the term has a product-generated result. -/
def ProdCalls (pe : ε) : {n : Nat} → Tm Empty Φ n → Prop
  | _, .fv _ => True
  | _, .bv _ => True
  | _, .unit => True
  | _, .op f a => (IsPure pe f → ProdTy (instrTrg (τ := Ty α) f)) ∧ ProdCalls pe a
  | _, .let₁ a b => ProdCalls pe a ∧ ProdCalls pe b
  | _, .pair a b => ProdCalls pe a ∧ ProdCalls pe b
  | _, .let₂ a b => ProdCalls pe a ∧ ProdCalls pe b
  | _, .inl a => ProdCalls pe a
  | _, .inr a => ProdCalls pe a
  | _, .case e l r => ProdCalls pe e ∧ ProdCalls pe l ∧ ProdCalls pe r
  | _, .abort a => ProdCalls pe a

/-- The tag of the restricted purity instance. -/
inductive RTag where
  | pure
  | eff
  deriving DecidableEq

open Classical in
/-- Pure exactly when declared pure at `pe` with a product-generated result. -/
@[instance_reducible] noncomputable def restrictEff (pe : ε) : HasEff Φ RTag where
  eff f := if IsPure pe f ∧ ProdTy (instrTrg (τ := Ty α) f) then .pure else .eff

namespace Bool

/-- A typed leaf whose declared-pure calls have product-generated results. -/
structure ProdLeaf (Φ : Type) [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε) {n : Nat}
    (Δ : BoundCtx (Ty α) n) (A : Ty α) where
  term : Tm Empty Φ n
  derivation : Derivation Φ Γ₀ Δ term A
  prodCalls : ProdCalls (α := α) pe term

variable {pe : ε} {n k : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}

/-- The raw tree of product-calling leaves. -/
def prodRaw (f : Fin k → Φ) (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i)))
    (T : QTree k (ProdLeaf Φ pe Δ A)) : Tm Empty Φ n :=
  (T.map (fun v => v.term)).raw (queryTerm f arg)

def prodRawDerivation (f : Fin k → Φ) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i))) :
    (T : QTree k (ProdLeaf Φ pe Δ A)) → Derivation Φ Γ₀ Δ (prodRaw f arg T) A
  | .leaf v => v.derivation
  | .node i l r => .case (queryDerivation f htrg arg i)
      ((prodRawDerivation f htrg arg l).rename (BoundCtx.Renaming.succ Δ .unit))
      ((prodRawDerivation f htrg arg r).rename (BoundCtx.Renaming.succ Δ .unit))

end Bool

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
