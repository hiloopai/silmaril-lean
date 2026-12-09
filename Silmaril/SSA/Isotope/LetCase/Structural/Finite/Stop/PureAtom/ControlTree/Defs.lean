module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Defs

/-! # Shared control trees of pure cases and effectful requests

A `ControlTree Φ Δ` interleaves two kinds of internal node:
- `node f arg l r` cases on a fixed declared-pure sum query `f(arg)`, as in
  `SumTree`;
- `req g a t` sends an effectful request `g(a)` and continues with `t` over
  the reply.
- `pair g a htrg t` sends an effectful request `g(a)` whose reply is a pair,
  and continues with `t` over its two components, `let₂ (x, y) = g(a) in t`.
  The components are bound as two slots, so an atom component can key a
  later case or argue a later request.
- `sum g a htrg l r` sends an effectful request `g(a)` whose reply is a sum,
  and inspects the reply: `case g(a) of inl x ⇒ l | inr y ⇒ r`. This is a
  deterministic observation of the one reply, not a pure query: it installs
  no key, and both branches are kept, each over its own payload.

Arguments are symbols over the context at the node, so they may use earlier
case payloads and earlier request replies. The tree is shared between the
two programs; each program fills the leaves with its own `LeafFill`.

- `T.KeysOK pe P` says every case node is declared pure with a key that is
  not a weakened ancestor key, and every request node is effectful.
- `T.FillOK pe P F` says every leaf query is declared pure, non-product and
  avoids the weakened ancestor keys, and every leaf body is product-calling.

A request step extends the path by `TreePath.req`, once per bound slot. It
installs no key and only weakens the keys above it.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- A finite tree of pure sum cases and effectful requests. -/
inductive ControlTree (Φ : Type) [HasTy Φ (Ty α)] : {n : Nat} → BoundCtx (Ty α) n → Type where
  | leaf {n : Nat} {Δ : BoundCtx (Ty α) n} : ControlTree Φ Δ
  | node {n : Nat} {Δ : BoundCtx (Ty α) n} (f : Φ) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B)
      (l : ControlTree Φ (Δ.snoc A)) (r : ControlTree Φ (Δ.snoc B)) : ControlTree Φ Δ
  | req {n : Nat} {Δ : BoundCtx (Ty α) n} (g : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) g))
      (t : ControlTree Φ (Δ.snoc (instrTrg (τ := Ty α) g))) : ControlTree Φ Δ
  | pair {n : Nat} {Δ : BoundCtx (Ty α) n} (g : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) g))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) g = .product A B)
      (t : ControlTree Φ ((Δ.snoc A).snoc B)) : ControlTree Φ Δ
  | sum {n : Nat} {Δ : BoundCtx (Ty α) n} (g : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) g))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) g = .coprod A B)
      (l : ControlTree Φ (Δ.snoc A)) (r : ControlTree Φ (Δ.snoc B)) : ControlTree Φ Δ

namespace ControlTree

/-- One leaf for every leaf of the tree. -/
def Fill : {n : Nat} → {Δ : BoundCtx (Ty α) n} → ControlTree Φ Δ → Ty α → Type
  | _, Δ, .leaf, C => LeafFill Φ Δ C
  | _, _, .node _ _ _ l r, C => l.Fill C × r.Fill C
  | _, _, .req _ _ t, C => t.Fill C
  | _, _, .pair _ _ _ t, C => t.Fill C
  | _, _, .sum _ _ _ l r, C => l.Fill C × r.Fill C

/-- The program of a filled tree. -/
def term : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : ControlTree Φ Δ) → {C : Ty α} →
    T.Fill C → Tm Empty Φ n
  | _, _, .leaf, _, F => bindQueries F.q F.body
  | _, _, .node f arg _ l r, _, F => .case (.op f arg.term) (l.term F.1) (r.term F.2)
  | _, _, .req g a t, _, F => .let₁ (.op g a.term) (t.term F)
  | _, _, .pair g a _ t, _, F => .let₂ (.op g a.term) (t.term F)
  | _, _, .sum g a _ l r, _, F => .case (.op g a.term) (l.term F.1) (r.term F.2)

def derivation : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : ControlTree Φ Δ) → {C : Ty α} →
    (F : T.Fill C) → Derivation Φ Γ₀ Δ (T.term F) C
  | _, _, .leaf, _, F => bindDerivation F.q F.deriv
  | _, _, .node _ arg htrg l r, _, F =>
      .case (opDerivation htrg arg.derivation) (l.derivation F.1) (r.derivation F.2)
  | _, _, .req g a t, _, F => .let₁ (.op (f := g) a.derivation) (t.derivation F)
  | _, _, .pair _ a htrg t, _, F => .let₂ (opDerivation htrg a.derivation) (t.derivation F)
  | _, _, .sum _ a htrg l r, _, F =>
      .case (opDerivation htrg a.derivation) (l.derivation F.1) (r.derivation F.2)

variable {ε : Type} [HasEff Φ ε]

/-- Every case node is declared pure with a key that is not a weakened
ancestor key; every request node is effectful. -/
def KeysOK (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → TreePath Φ Δ → ControlTree Φ Δ →
    Prop
  | _, _, _, .leaf => True
  | _, _, P, .node f arg htrg l r =>
      IsPure pe f ∧ (⟨f, arg⟩ : Query Φ _) ∉ P.keys ∧
        l.KeysOK pe (P.left f arg htrg) ∧ r.KeysOK pe (P.right f arg htrg)
  | _, _, P, .req g _ t => ¬ IsPure pe g ∧ t.KeysOK pe (P.req _)
  | _, _, P, .pair g _ (A := A) (B := B) _ t => ¬ IsPure pe g ∧ t.KeysOK pe ((P.req A).req B)
  | _, _, P, .sum g _ (A := A) (B := B) _ l r =>
      ¬ IsPure pe g ∧ l.KeysOK pe (P.req A) ∧ r.KeysOK pe (P.req B)

/-- Every leaf query is declared pure, non-product and avoids the weakened
ancestor keys; every leaf body is product-calling. -/
def FillOK (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → TreePath Φ Δ →
    (T : ControlTree Φ Δ) → {C : Ty α} → T.Fill C → Prop
  | _, _, P, .leaf, _, F =>
      (∀ i, F.q i ∉ P.keys ∧ IsPure pe (F.q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (F.q i).op)) ∧
        ProdCalls (α := α) pe F.body
  | _, _, P, .node f arg htrg l r, _, F =>
      l.FillOK pe (P.left f arg htrg) F.1 ∧ r.FillOK pe (P.right f arg htrg) F.2
  | _, _, P, .req _ _ t, _, F => t.FillOK pe (P.req _) F
  | _, _, P, .pair _ _ (A := A) (B := B) _ t, _, F => t.FillOK pe ((P.req A).req B) F
  | _, _, P, .sum _ _ (A := A) (B := B) _ l r, _, F =>
      l.FillOK pe (P.req A) F.1 ∧ r.FillOK pe (P.req B) F.2

end ControlTree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
