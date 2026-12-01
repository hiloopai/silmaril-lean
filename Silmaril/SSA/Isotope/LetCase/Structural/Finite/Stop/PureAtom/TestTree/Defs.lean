module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Defs

/-! # Trees of fixed pure tests over a segment input

A `TestTree Φ Δ Γ` cases on fixed sum queries whose arguments are over the
segment input context `Δ`. Node keys do not use earlier test payloads. Each
program has its own tree: the order of the tests, which tests are made on
which path, and where the tree stops may all differ between programs.

The tree is read at a context `Γ` extending `Δ` by the payloads bound so
far. A renaming `W : Δ → Γ` places the keys. The program of a tree over `Δ`
is `T.term (.id Δ) F`.

Leaves are typed bodies (`LeafBody`). They may use their own payloads and
may make effectful requests. `T.TestsPure pe` says every test is declared
pure; `T.BodiesOK pe F` says every leaf body is product-calling.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- A finite tree of cases on fixed sum queries over `Δ`. -/
inductive TestTree (Φ : Type) [HasTy Φ (Ty α)] {d : Nat} (Δ : BoundCtx (Ty α) d) :
    {n : Nat} → BoundCtx (Ty α) n → Type where
  | leaf {n : Nat} {Γ : BoundCtx (Ty α) n} : TestTree Φ Δ Γ
  | node {n : Nat} {Γ : BoundCtx (Ty α) n} (k : Query Φ Δ) {A B : Ty α}
      (htrg : instrTrg (τ := Ty α) k.op = .coprod A B)
      (l : TestTree Φ Δ (Γ.snoc A)) (r : TestTree Φ Δ (Γ.snoc B)) : TestTree Φ Δ Γ

/-- A typed leaf body. -/
structure LeafBody (Φ : Type) [HasTy Φ (Ty α)] {n : Nat} (Γ : BoundCtx (Ty α) n) (C : Ty α) where
  body : Tm Empty Φ n
  deriv : Derivation Φ Γ₀ Γ body C

namespace TestTree

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

/-- One body for every leaf. -/
def Fill : {n : Nat} → {Γ : BoundCtx (Ty α) n} → TestTree Φ Δ Γ → Ty α → Type
  | _, Γ, .leaf, C => LeafBody Φ Γ C
  | _, _, .node _ _ l r, C => l.Fill C × r.Fill C

/-- The program, with keys placed by `W`. -/
def term : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) →
    BoundCtx.Renaming Δ Γ → {C : Ty α} → T.Fill C → Tm Empty Φ n
  | _, _, .leaf, _, _, F => F.body
  | _, Γ, .node k (A := A) (B := B) _ l r, W, _, F =>
      .case (.op k.op ((k.arg.rename W).term))
        (l.term (W.comp (BoundCtx.Renaming.succ Γ A)) F.1)
        (r.term (W.comp (BoundCtx.Renaming.succ Γ B)) F.2)

def derivation : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) →
    (W : BoundCtx.Renaming Δ Γ) → {C : Ty α} → (F : T.Fill C) →
      Derivation Φ Γ₀ Γ (T.term W F) C
  | _, _, .leaf, _, _, F => F.deriv
  | _, Γ, .node k (A := A) (B := B) htrg l r, W, _, F =>
      .case (opDerivation htrg (k.arg.rename W).derivation)
        (l.derivation (W.comp (BoundCtx.Renaming.succ Γ A)) F.1)
        (r.derivation (W.comp (BoundCtx.Renaming.succ Γ B)) F.2)

/-- The keys tested anywhere in the tree. -/
def keys : {n : Nat} → {Γ : BoundCtx (Ty α) n} → TestTree Φ Δ Γ → List (Query Φ Δ)
  | _, _, .leaf => []
  | _, _, .node k _ l r => k :: (l.keys ++ r.keys)

variable {ε : Type} [HasEff Φ ε]

/-- Every test is declared pure. -/
def TestsPure (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → TestTree Φ Δ Γ → Prop
  | _, _, .leaf => True
  | _, _, .node k _ l r => IsPure pe k.op ∧ l.TestsPure pe ∧ r.TestsPure pe

/-- Every leaf body is product-calling. -/
def BodiesOK (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) →
    {C : Ty α} → T.Fill C → Prop
  | _, _, .leaf, _, F => ProdCalls (α := α) pe F.body
  | _, _, .node _ _ l r, _, F => l.BodiesOK pe F.1 ∧ r.BodiesOK pe F.2

end TestTree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
