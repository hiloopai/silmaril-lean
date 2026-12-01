module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TwoSeg.Defs

/-! # Test segments around requests, to any finite depth

A `LeafKit` packages a class of typed residuals for the leaves of a test
segment: their type, term, derivation, well-formedness `ok`, and renaming.

- `TestTree.LFill K T` gives every leaf of `T` a residual of kit `K`.
  `TestTree.mapKeys` renames the keys of a test tree, and `TestTree.mapLF`
  renames its residuals.
- `ReqStep K Γ` is one effectful request whose argument may use earlier
  payloads and replies. It is followed by a next segment of fixed pure tests
  over the context with the reply, whose leaves are residuals of `K`.
- `reqKit pe K` makes request steps a kit. `ok` requires:
  - an effectful request;
  - pure tests;
  - keys that mention the reply;
  - `ok` residuals.
- `spineKit pe` has terminal spine leaves.
- `segKit pe k` is the kit of `k` request steps followed by terminal spines.

A program of depth `k` is a test tree over its input with `segKit pe k`
leaves. Both programs compared must have the same depth.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- A class of typed residuals. -/
structure LeafKit (Φ : Type) [HasTy Φ (Ty α)] (C : Ty α) where
  Leaf : {n : Nat} → BoundCtx (Ty α) n → Type
  term : {n : Nat} → {Γ : BoundCtx (Ty α) n} → Leaf Γ → Tm Empty Φ n
  deriv : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (x : Leaf Γ) → Derivation Φ Γ₀ Γ (term x) C
  ok : {n : Nat} → {Γ : BoundCtx (Ty α) n} → Leaf Γ → Prop
  rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    BoundCtx.Renaming Γ Γ' → Leaf Γ → Leaf Γ'

namespace TestTree

variable {d e : Nat} {Δ : BoundCtx (Ty α) d} {Δ' : BoundCtx (Ty α) e} {C : Ty α}

/-- One residual of kit `K` for every leaf. -/
def LFill (K : LeafKit Φ C) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → TestTree Φ Δ Γ → Type
  | _, Γ, .leaf => K.Leaf Γ
  | _, _, .node _ _ l r => l.LFill K × r.LFill K

/-- Residuals read as leaf bodies. -/
def toFillL (K : LeafKit Φ C) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) →
    T.LFill K → T.Fill C
  | _, _, .leaf, x => ⟨K.term x, K.deriv x⟩
  | _, _, .node _ _ l r, F => (l.toFillL K F.1, r.toFillL K F.2)

/-- Every residual is `ok`. -/
def LOK (K : LeafKit Φ C) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) →
    T.LFill K → Prop
  | _, _, .leaf, x => K.ok x
  | _, _, .node _ _ l r, F => l.LOK K F.1 ∧ r.LOK K F.2

/-- A test tree with its keys renamed, read at any context. -/
def mapKeys (U : BoundCtx.Renaming Δ Δ') : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} →
    TestTree Φ Δ Γ₁ → {n : Nat} → {Γ : BoundCtx (Ty α) n} → TestTree Φ Δ' Γ
  | _, _, .leaf, _, _ => .leaf
  | _, _, .node k htrg l r, _, _ => .node (k.rename U) htrg (l.mapKeys U) (r.mapKeys U)

/-- Its residuals, renamed by `V`. -/
def mapLF (K : LeafKit Φ C) (U : BoundCtx.Renaming Δ Δ') : {n₁ : Nat} →
    {Γ₁ : BoundCtx (Ty α) n₁} → (T : TestTree Φ Δ Γ₁) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    BoundCtx.Renaming Γ₁ Γ → T.LFill K → (T.mapKeys U (Γ := Γ)).LFill K
  | _, _, .leaf, _, _, V, x => K.rename V x
  | _, _, .node _ (A := A) (B := B) _ l r, _, _, V, F =>
      (l.mapLF K U (V.up A) F.1, r.mapLF K U (V.up B) F.2)

end TestTree

/-- A request followed by a next segment with residuals of kit `K`. -/
structure ReqStep {C : Ty α} (K : LeafKit Φ C) {n : Nat} (Γ : BoundCtx (Ty α) n) where
  g : Φ
  a : Symbol Γ (instrSrc (τ := Ty α) g)
  next : TestTree Φ (Γ.snoc (instrTrg (τ := Ty α) g)) (Γ.snoc (instrTrg (τ := Ty α) g))
  fill : next.LFill K

variable {ε : Type} [HasEff Φ ε] {C : Ty α}

/-- Request steps as a kit. -/
noncomputable def reqKit (pe : ε) (K : LeafKit Φ C) : LeafKit Φ C where
  Leaf Γ := ReqStep K Γ
  term L := .let₁ (.op L.g L.a.term) (L.next.term (.id _) (L.next.toFillL K L.fill))
  deriv L := .let₁ (.op (f := L.g) L.a.derivation) (L.next.derivation (.id _) (L.next.toFillL K L.fill))
  ok L := ¬ IsPure pe L.g ∧ L.next.TestsPure pe ∧ (∀ k ∈ L.next.keys, k.UsesTop) ∧ L.next.LOK K L.fill
  rename X L := ⟨L.g, L.a.rename X, L.next.mapKeys (X.up _), L.next.mapLF K (X.up _) (X.up _) L.fill⟩

/-- Terminal spines as a kit. -/
noncomputable def spineKit (pe : ε) : LeafKit Φ C where
  Leaf Γ := SpineLeaf Φ Γ C
  term L := L.term
  deriv L := L.derivation
  ok L := L.OK pe
  rename W L := L.rename W

/-- `k` request steps, then terminal spines. -/
noncomputable def segKit (pe : ε) : Nat → LeafKit Φ C
  | 0 => spineKit pe
  | k + 1 => reqKit pe (segKit pe k)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
