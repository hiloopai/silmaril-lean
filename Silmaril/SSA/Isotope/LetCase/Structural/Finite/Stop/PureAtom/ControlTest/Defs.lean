module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree.Defs

/-! # Shared control trees ending in each program's own test trees

The two programs share a control tree of pure sum cases and requests. At
each leaf, each program supplies its own `TestLeaf`, a `TestTree` over the
leaf's entry context with its own bodies.
- The keys may use every case payload and request reply of the prefix.
- The order of the tests, the tests made on each path, and the stopping
  points may all differ between the programs.
- Bodies are product-calling, so they may make requests.

`L.OK pe P` says:
- every test is declared pure;
- every body is product-calling;
- every key differs from the path keys, weakened to the leaf.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- A test tree over the leaf context with its bodies. -/
structure TestLeaf (Φ : Type) [HasTy Φ (Ty α)] {n : Nat} (Γ : BoundCtx (Ty α) n) (C : Ty α) where
  tests : TestTree Φ Γ Γ
  fill : tests.Fill C

namespace TestLeaf

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α}

def term (L : TestLeaf Φ Γ C) : Tm Empty Φ n := L.tests.term (.id Γ) L.fill

def derivation (L : TestLeaf Φ Γ C) : Derivation Φ Γ₀ Γ L.term C :=
  L.tests.derivation (.id Γ) L.fill

/-- Pure tests, product-calling bodies, keys avoiding the path keys. -/
def OK {ε : Type} [HasEff Φ ε] (pe : ε) (L : TestLeaf Φ Γ C) (P : TreePath Φ Γ) : Prop :=
  L.tests.TestsPure pe ∧ L.tests.BodiesOK pe L.fill ∧ ∀ k ∈ L.tests.keys, k ∉ P.keys

end TestLeaf

namespace ControlTree

/-- One test leaf for every leaf of the tree. -/
def TestFill : {n : Nat} → {Δ : BoundCtx (Ty α) n} → ControlTree Φ Δ → Ty α → Type
  | _, Δ, .leaf, C => TestLeaf Φ Δ C
  | _, _, .node _ _ _ l r, C => l.TestFill C × r.TestFill C
  | _, _, .req _ _ t, C => t.TestFill C
  | _, _, .pair _ _ _ t, C => t.TestFill C
  | _, _, .sum _ _ _ l r, C => l.TestFill C × r.TestFill C

def testTerm : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : ControlTree Φ Δ) → {C : Ty α} →
    T.TestFill C → Tm Empty Φ n
  | _, _, .leaf, _, F => F.term
  | _, _, .node f arg _ l r, _, F => .case (.op f arg.term) (l.testTerm F.1) (r.testTerm F.2)
  | _, _, .req g a t, _, F => .let₁ (.op g a.term) (t.testTerm F)
  | _, _, .pair g a _ t, _, F => .let₂ (.op g a.term) (t.testTerm F)
  | _, _, .sum g a _ l r, _, F => .case (.op g a.term) (l.testTerm F.1) (r.testTerm F.2)

def testDerivation : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : ControlTree Φ Δ) →
    {C : Ty α} → (F : T.TestFill C) → Derivation Φ Γ₀ Δ (T.testTerm F) C
  | _, _, .leaf, _, F => F.derivation
  | _, _, .node _ arg htrg l r, _, F =>
      .case (opDerivation htrg arg.derivation) (l.testDerivation F.1) (r.testDerivation F.2)
  | _, _, .req g a t, _, F => .let₁ (.op (f := g) a.derivation) (t.testDerivation F)
  | _, _, .pair _ a htrg t, _, F => .let₂ (opDerivation htrg a.derivation) (t.testDerivation F)
  | _, _, .sum _ a htrg l r, _, F =>
      .case (opDerivation htrg a.derivation) (l.testDerivation F.1) (r.testDerivation F.2)

variable {ε : Type} [HasEff Φ ε]

/-- Every test leaf is `OK` for its path. -/
def TestOK (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → TreePath Φ Δ →
    (T : ControlTree Φ Δ) → {C : Ty α} → T.TestFill C → Prop
  | _, _, P, .leaf, _, F => F.OK pe P
  | _, _, P, .node f arg htrg l r, _, F =>
      l.TestOK pe (P.left f arg htrg) F.1 ∧ r.TestOK pe (P.right f arg htrg) F.2
  | _, _, P, .req _ _ t, _, F => t.TestOK pe (P.req _) F
  | _, _, P, .pair _ _ (A := A) (B := B) _ t, _, F => t.TestOK pe ((P.req A).req B) F
  | _, _, P, .sum _ _ (A := A) (B := B) _ l r, _, F =>
      l.TestOK pe (P.req A) F.1 ∧ r.TestOK pe (P.req B) F.2

end ControlTree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
