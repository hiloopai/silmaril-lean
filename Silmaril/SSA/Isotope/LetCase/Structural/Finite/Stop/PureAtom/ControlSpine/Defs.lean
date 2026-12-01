module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply.Defs

/-! # Shared control trees with each program's own terminal spines

The two programs share a control tree of pure sum cases and requests (the
prefix). At each leaf, each program supplies its own `SpineLeaf`:
- a terminal spine of requests, whose operators, count and arguments are
  free;
- a pure body after it.

Spine arguments may use the case payloads and replies of the prefix, and
earlier replies of the spine.

`T.SpineFill C` has one spine leaf per leaf of `T`. `T.SpineOK pe F` says
every terminal spine is effectful and every final body is pure and
product-calling.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Pure Tm)
open Reply (Γ₀)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- A terminal spine of requests followed by a body. -/
structure SpineLeaf (Φ : Type) [HasTy Φ (Ty α)] {n : Nat} (Γ : BoundCtx (Ty α) n) (C : Ty α) where
  sp : Spine Φ Γ
  body : Tm Empty Φ sp.size
  deriv : Derivation Φ Γ₀ sp.finalCtx body C

namespace SpineLeaf

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α}

def term (L : SpineLeaf Φ Γ C) : Tm Empty Φ n := L.sp.requests L.body

def derivation (L : SpineLeaf Φ Γ C) : Derivation Φ Γ₀ Γ L.term C := L.sp.requestsDerivation L.deriv

/-- The spine is effectful and the body is pure and product-calling. -/
def OK {ε : Type} [HasEff Φ ε] (pe : ε) (L : SpineLeaf Φ Γ C) : Prop :=
  L.sp.Effectful pe ∧ Pure pe L.body ∧ ProdCalls (α := α) pe L.body

end SpineLeaf

namespace ControlTree

/-- One spine leaf for every leaf of the tree. -/
def SpineFill : {n : Nat} → {Δ : BoundCtx (Ty α) n} → ControlTree Φ Δ → Ty α → Type
  | _, Δ, .leaf, C => SpineLeaf Φ Δ C
  | _, _, .node _ _ _ l r, C => l.SpineFill C × r.SpineFill C
  | _, _, .req _ _ t, C => t.SpineFill C
  | _, _, .pair _ _ _ t, C => t.SpineFill C
  | _, _, .sum _ _ _ l r, C => l.SpineFill C × r.SpineFill C

/-- The program of a tree with spine leaves. -/
def spineTerm : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : ControlTree Φ Δ) → {C : Ty α} →
    T.SpineFill C → Tm Empty Φ n
  | _, _, .leaf, _, F => F.term
  | _, _, .node f arg _ l r, _, F => .case (.op f arg.term) (l.spineTerm F.1) (r.spineTerm F.2)
  | _, _, .req g a t, _, F => .let₁ (.op g a.term) (t.spineTerm F)
  | _, _, .pair g a _ t, _, F => .let₂ (.op g a.term) (t.spineTerm F)
  | _, _, .sum g a _ l r, _, F => .case (.op g a.term) (l.spineTerm F.1) (r.spineTerm F.2)

def spineDerivation : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : ControlTree Φ Δ) →
    {C : Ty α} → (F : T.SpineFill C) → Derivation Φ Γ₀ Δ (T.spineTerm F) C
  | _, _, .leaf, _, F => F.derivation
  | _, _, .node _ arg htrg l r, _, F =>
      .case (opDerivation htrg arg.derivation) (l.spineDerivation F.1) (r.spineDerivation F.2)
  | _, _, .req g a t, _, F => .let₁ (.op (f := g) a.derivation) (t.spineDerivation F)
  | _, _, .pair _ a htrg t, _, F => .let₂ (opDerivation htrg a.derivation) (t.spineDerivation F)
  | _, _, .sum _ a htrg l r, _, F =>
      .case (opDerivation htrg a.derivation) (l.spineDerivation F.1) (r.spineDerivation F.2)

variable {ε : Type} [HasEff Φ ε]

/-- Every spine leaf is `OK`. -/
def SpineOK (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : ControlTree Φ Δ) →
    {C : Ty α} → T.SpineFill C → Prop
  | _, _, .leaf, _, F => F.OK pe
  | _, _, .node _ _ _ l r, _, F => l.SpineOK pe F.1 ∧ r.SpineOK pe F.2
  | _, _, .req _ _ t, _, F => t.SpineOK pe F
  | _, _, .pair _ _ _ t, _, F => t.SpineOK pe F
  | _, _, .sum _ _ _ l r, _, F => l.SpineOK pe F.1 ∧ r.SpineOK pe F.2

end ControlTree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
