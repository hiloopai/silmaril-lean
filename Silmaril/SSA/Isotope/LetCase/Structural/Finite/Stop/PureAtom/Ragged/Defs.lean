module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg.Defs

/-! # Segments that may return or request, at different depths

After each fixed-test segment, each branch independently either returns or
issues one request and runs its next segment.

- `retKit pe` has returns: typed bodies (`LeafBody`) that are pure with
  product-free calls (`ProdCalls`), so their runs return without any
  request. There is no effectful terminal grammar.
- `orKit K₁ K₂` offers a residual of either kit.
- `raggedKit pe k` allows at most `k` further requests: a return, or a
  request step whose next segment has leaves of `raggedKit pe (k - 1)`.
  Different branches and different programs may stop at different depths.
- `liftLeaf` reads a residual at bound `k` at bound `k + 1`, unchanged.
- `unroll` turns a terminal request spine with a returning body into
  request steps with empty intervening segments.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Pure Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {C : Ty α}

/-- Returns as a kit: typed bodies (`LeafBody`), pure with product-free
calls. -/
noncomputable def retKit (pe : ε) : LeafKit Φ C where
  Leaf Γ := LeafBody Φ Γ C
  term L := L.body
  deriv L := L.deriv
  ok L := Pure pe L.body ∧ ProdCalls (α := α) pe L.body
  rename W L := ⟨L.body.rename W.toFun,
    Classical.choice (Derivation.ofHasType (L.deriv.toHasType.rename W))⟩

/-- A residual of either kit. -/
def orKit (K₁ K₂ : LeafKit Φ C) : LeafKit Φ C where
  Leaf Γ := K₁.Leaf Γ ⊕ K₂.Leaf Γ
  term
    | .inl x => K₁.term x
    | .inr y => K₂.term y
  deriv
    | .inl x => K₁.deriv x
    | .inr y => K₂.deriv y
  ok
    | .inl x => K₁.ok x
    | .inr y => K₂.ok y
  rename W
    | .inl x => .inl (K₁.rename W x)
    | .inr y => .inr (K₂.rename W y)

/-- At most `k` further requests: return, or request then a segment. -/
noncomputable def raggedKit (pe : ε) : Nat → LeafKit Φ C
  | 0 => retKit pe
  | k + 1 => orKit (retKit pe) (reqKit pe (raggedKit pe k))

namespace TestTree

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

/-- Residuals mapped leafwise. -/
def mapLeaves {K K' : LeafKit Φ C}
    (f : {n : Nat} → {Γ : BoundCtx (Ty α) n} → K.Leaf Γ → K'.Leaf Γ) :
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) → T.LFill K → T.LFill K'
  | _, _, .leaf, x => f x
  | _, _, .node _ _ l r, F => (l.mapLeaves f F.1, r.mapLeaves f F.2)

end TestTree

/-- A residual at bound `k`, read at bound `k + 1`. -/
noncomputable def liftLeaf (pe : ε) : (k : Nat) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (raggedKit (Φ := Φ) (C := C) pe k).Leaf Γ → (raggedKit (Φ := Φ) (C := C) pe (k + 1)).Leaf Γ
  | 0, _, _, x => (Sum.inl x : LeafBody Φ _ C ⊕ _)
  | _ + 1, _, _, .inl x => .inl x
  | k + 1, _, _, .inr L =>
      .inr (⟨L.g, L.a, L.next, L.next.mapLeaves (liftLeaf pe k) L.fill⟩ :
        ReqStep (raggedKit pe (k + 1)) _)

/-- Number of requests of a spine. -/
def Spine.depth : {n : Nat} → {Δ : BoundCtx (Ty α) n} → Spine Φ Δ → Nat
  | _, _, .done => 0
  | _, _, .step _ _ rest => rest.depth + 1

/-- A terminal request spine with a returning body, unrolled into request
steps with empty intervening segments. -/
noncomputable def unroll (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (sp : Spine Φ Δ) →
    (body : Tm Empty Φ sp.size) → Derivation Φ Γ₀ sp.finalCtx body C →
    (raggedKit (Φ := Φ) (C := C) pe sp.depth).Leaf Δ
  | _, _, .done, body, d => (⟨body, d⟩ : LeafBody Φ _ C)
  | _, _, .step g a rest, body, d =>
      .inr (⟨g, a, .leaf, unroll pe rest body d⟩ : ReqStep (raggedKit pe rest.depth) _)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
