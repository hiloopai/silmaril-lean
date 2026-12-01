module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave.Defs

/-! # Shared trees of declared-pure sum queries

- A `SumTree Φ Δ` is a finite tree whose internal nodes case on a fixed
  declared-pure sum query `f(arg) : A + B`. The argument is a symbolic value
  over the context at the node, so it may use payloads bound by ancestor
  nodes. The tree is shared between the two programs compared.
- `T.Fill C` gives, at every leaf, a program's own list of fixed queries over
  the leaf context and its body. `T.term F` is the program.
- A `TreePath Φ Γ` records the ancestor nodes and branch directions leading
  to a context `Γ`. `P.keys` lists their keys, each weakened to `Γ`. A
  `req` step is a binder that installs no key, such as a request reply; it
  only weakens the keys above it.
- `T.KeysOK pe P` says every node query is declared pure and its key is not
  a weakened ancestor key. `T.FillOK pe P F` says every leaf query is
  declared pure, has a non-product result and avoids the weakened ancestor
  keys, and every leaf body is product-calling.

Keys may use the same operators as their ancestors. Exact ancestor repeats
are excluded here.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- A finite tree of cases on declared-pure sum queries. -/
inductive SumTree (Φ : Type) [HasTy Φ (Ty α)] : {n : Nat} → BoundCtx (Ty α) n → Type where
  | leaf {n : Nat} {Δ : BoundCtx (Ty α) n} : SumTree Φ Δ
  | node {n : Nat} {Δ : BoundCtx (Ty α) n} (f : Φ) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B)
      (l : SumTree Φ (Δ.snoc A)) (r : SumTree Φ (Δ.snoc B)) : SumTree Φ Δ

/-- A program's own leaf: a list of fixed queries and a typed body. -/
structure LeafFill (Φ : Type) [HasTy Φ (Ty α)] {n : Nat} (Δ : BoundCtx (Ty α) n) (C : Ty α) where
  k : Nat
  q : Fin k → Query Φ Δ
  body : Tm Empty Φ (n + k)
  deriv : Derivation Φ Γ₀ (answerCtx Δ q) body C

namespace SumTree

/-- One leaf for every leaf of the tree. -/
def Fill : {n : Nat} → {Δ : BoundCtx (Ty α) n} → SumTree Φ Δ → Ty α → Type
  | _, Δ, .leaf, C => LeafFill Φ Δ C
  | _, _, .node _ _ _ l r, C => l.Fill C × r.Fill C

/-- The program of a filled tree. -/
def term : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : SumTree Φ Δ) → {C : Ty α} →
    T.Fill C → Tm Empty Φ n
  | _, _, .leaf, _, F => bindQueries F.q F.body
  | _, _, .node f arg _ l r, _, F => .case (.op f arg.term) (l.term F.1) (r.term F.2)

def derivation : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : SumTree Φ Δ) → {C : Ty α} →
    (F : T.Fill C) → Derivation Φ Γ₀ Δ (T.term F) C
  | _, _, .leaf, _, F => bindDerivation F.q F.deriv
  | _, _, .node _ arg htrg l r, _, F =>
      .case (opDerivation htrg arg.derivation) (l.derivation F.1) (r.derivation F.2)

end SumTree

/-- The ancestor nodes and branch directions leading to a context. -/
inductive TreePath (Φ : Type) [HasTy Φ (Ty α)] : {n : Nat} → BoundCtx (Ty α) n → Type where
  | root {n : Nat} {Δ : BoundCtx (Ty α) n} : TreePath Φ Δ
  | left {n : Nat} {Γ : BoundCtx (Ty α) n} (P : TreePath Φ Γ) (f : Φ)
      (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {A B : Ty α}
      (htrg : instrTrg (τ := Ty α) f = .coprod A B) : TreePath Φ (Γ.snoc A)
  | right {n : Nat} {Γ : BoundCtx (Ty α) n} (P : TreePath Φ Γ) (f : Φ)
      (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {A B : Ty α}
      (htrg : instrTrg (τ := Ty α) f = .coprod A B) : TreePath Φ (Γ.snoc B)
  /-- A binder that installs no pin, such as the reply of a request. -/
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} (P : TreePath Φ Γ) (R : Ty α) : TreePath Φ (Γ.snoc R)

/-- The ancestor keys, weakened to the end of the path. -/
def TreePath.keys : {n : Nat} → {Γ : BoundCtx (Ty α) n} → TreePath Φ Γ → List (Query Φ Γ)
  | _, _, .root => []
  | _, _, .left (Γ := Γ) P f arg (A := A) _ =>
      (P.keys.map (Query.rename (BoundCtx.Renaming.succ Γ A))) ++ [branchKey f arg A]
  | _, _, .right (Γ := Γ) P f arg (B := B) _ =>
      (P.keys.map (Query.rename (BoundCtx.Renaming.succ Γ B))) ++ [branchKey f arg B]
  | _, _, .req (Γ := Γ) P R => P.keys.map (Query.rename (BoundCtx.Renaming.succ Γ R))

namespace SumTree

variable {ε : Type} [HasEff Φ ε]

/-- Every node query is declared pure and its key is not a weakened ancestor
key. -/
def KeysOK (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → TreePath Φ Δ → SumTree Φ Δ → Prop
  | _, _, _, .leaf => True
  | _, _, P, .node f arg htrg l r =>
      IsPure pe f ∧ (⟨f, arg⟩ : Query Φ _) ∉ P.keys ∧
        l.KeysOK pe (P.left f arg htrg) ∧ r.KeysOK pe (P.right f arg htrg)

/-- Every leaf query is declared pure, non-product and avoids the weakened
ancestor keys; every leaf body is product-calling. -/
def FillOK (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → TreePath Φ Δ →
    (T : SumTree Φ Δ) → {C : Ty α} → T.Fill C → Prop
  | _, _, P, .leaf, _, F =>
      (∀ i, F.q i ∉ P.keys ∧ IsPure pe (F.q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (F.q i).op)) ∧
        ProdCalls (α := α) pe F.body
  | _, _, P, .node f arg htrg l r, _, F =>
      l.FillOK pe (P.left f arg htrg) F.1 ∧ r.FillOK pe (P.right f arg htrg) F.2

end SumTree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
