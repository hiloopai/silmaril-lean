module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Defs

/-! # An explicit basis of fixed pure tests

- A `TKey Φ Δ` is a fixed query over `Δ` with its sum result type.
- `basisTree ks W` is the full case basis on a list of keys: every key is
  tested in order on every path. Its keys are placed by `W`, and its leaves
  are empty. The tree depends only on the keys.
- `T.SFill C` gives a test tree spine leaves. `T.toFill` reads them as
  leaf bodies, and `T.SpineOK pe` says every spine leaf is `OK`.
- `T.tkeys` lists the typed keys of a test tree.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- A fixed query with its sum result type. -/
structure TKey (Φ : Type) [HasTy Φ (Ty α)] {d : Nat} (Δ : BoundCtx (Ty α) d) where
  key : Query Φ Δ
  A : Ty α
  B : Ty α
  htrg : instrTrg (τ := Ty α) key.op = .coprod A B

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

/-- The full case basis on a list of keys. -/
def basisTree : (ks : List (TKey Φ Δ)) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    BoundCtx.Renaming Δ Γ → ControlTree Φ Γ
  | [], _, _, _ => .leaf
  | k :: ks, _, Γ, W =>
      .node k.key.op (k.key.arg.rename W) k.htrg
        (basisTree ks (W.comp (BoundCtx.Renaming.succ Γ k.A)))
        (basisTree ks (W.comp (BoundCtx.Renaming.succ Γ k.B)))

namespace TestTree

/-- The typed keys of a test tree. -/
def tkeys : {n : Nat} → {Γ : BoundCtx (Ty α) n} → TestTree Φ Δ Γ → List (TKey Φ Δ)
  | _, _, .leaf => []
  | _, _, .node k htrg l r => ⟨k, _, _, htrg⟩ :: (l.tkeys ++ r.tkeys)

/-- One spine leaf for every leaf. -/
def SFill : {n : Nat} → {Γ : BoundCtx (Ty α) n} → TestTree Φ Δ Γ → Ty α → Type
  | _, Γ, .leaf, C => SpineLeaf Φ Γ C
  | _, _, .node _ _ l r, C => l.SFill C × r.SFill C

/-- Spine leaves read as leaf bodies. -/
def toFill : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) → {C : Ty α} →
    T.SFill C → T.Fill C
  | _, _, .leaf, _, L => ⟨L.term, L.derivation⟩
  | _, _, .node _ _ l r, _, F => (l.toFill F.1, r.toFill F.2)

variable {ε : Type} [HasEff Φ ε]

/-- Every spine leaf is `OK`. -/
def SpineOK (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) →
    {C : Ty α} → T.SFill C → Prop
  | _, _, .leaf, _, L => L.OK pe
  | _, _, .node _ _ l r, _, F => l.SpineOK pe F.1 ∧ r.SpineOK pe F.2

end TestTree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
