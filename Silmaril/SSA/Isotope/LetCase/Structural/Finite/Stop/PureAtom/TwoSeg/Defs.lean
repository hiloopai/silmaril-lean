module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Defs

/-! # Two segments of fixed pure tests around a request

Each program is a first segment of fixed pure tests over its input. At
each first-segment leaf it continues with a `ReqLeaf`:
- one effectful request `g(a)`, whose argument may use the selected
  payloads;
- a second segment of fixed pure tests over the leaf context and the reply,
  with terminal spine leaves.

The two programs choose all of these independently.

- `symUsesTop`, `Query.UsesTop`: the value mentions the newest slot. A
  second-segment key that mentions the reply can never be a key from before
  the request, weakened across it.
- `L.OK pe`:
  - the request is effectful;
  - the second segment's tests are declared pure;
  - every second-segment key mentions the reply;
  - its spine leaves are `OK`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- The value mentions the newest slot. -/
def symUsesTop {n : Nat} {Δ : BoundCtx (Ty α) (n + 1)} : {A : Ty α} → Symbol Δ A → Prop
  | _, .var i _ _ => i = 0
  | _, .unit => False
  | _, .pair a b => symUsesTop a ∨ symUsesTop b
  | _, .inl a => symUsesTop a
  | _, .inr b => symUsesTop b

/-- The key mentions the newest slot. -/
def Query.UsesTop {n : Nat} {Δ : BoundCtx (Ty α) (n + 1)} (q : Query Φ Δ) : Prop := symUsesTop q.arg

/-- A request followed by a second segment of tests with spine leaves. -/
structure ReqLeaf (Φ : Type) [HasTy Φ (Ty α)] {n : Nat} (Γ : BoundCtx (Ty α) n) (C : Ty α) where
  g : Φ
  a : Symbol Γ (instrSrc (τ := Ty α) g)
  next : TestTree Φ (Γ.snoc (instrTrg (τ := Ty α) g)) (Γ.snoc (instrTrg (τ := Ty α) g))
  fill : next.SFill C

namespace ReqLeaf

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α}

def term (L : ReqLeaf Φ Γ C) : Tm Empty Φ n :=
  .let₁ (.op L.g L.a.term) (L.next.term (.id _) (L.next.toFill L.fill))

def derivation (L : ReqLeaf Φ Γ C) : Derivation Φ Γ₀ Γ L.term C :=
  .let₁ (.op (f := L.g) L.a.derivation) (L.next.derivation (.id _) (L.next.toFill L.fill))

/-- Effectful request; pure, reply-keyed second segment; `OK` spine
leaves. -/
def OK {ε : Type} [HasEff Φ ε] (pe : ε) (L : ReqLeaf Φ Γ C) : Prop :=
  ¬ IsPure pe L.g ∧ L.next.TestsPure pe ∧ (∀ k ∈ L.next.keys, k.UsesTop) ∧ L.next.SpineOK pe L.fill

end ReqLeaf

namespace TestTree

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

/-- One request leaf for every leaf. -/
def RFill : {n : Nat} → {Γ : BoundCtx (Ty α) n} → TestTree Φ Δ Γ → Ty α → Type
  | _, Γ, .leaf, C => ReqLeaf Φ Γ C
  | _, _, .node _ _ l r, C => l.RFill C × r.RFill C

/-- Request leaves read as leaf bodies. -/
def toFillR : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) → {C : Ty α} →
    T.RFill C → T.Fill C
  | _, _, .leaf, _, L => ⟨L.term, L.derivation⟩
  | _, _, .node _ _ l r, _, F => (l.toFillR F.1, r.toFillR F.2)

variable {ε : Type} [HasEff Φ ε]

/-- Every request leaf is `OK`. -/
def ReqOK (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) →
    {C : Ty α} → T.RFill C → Prop
  | _, _, .leaf, _, L => L.OK pe
  | _, _, .node _ _ l r, _, F => l.ReqOK pe F.1 ∧ r.ReqOK pe F.2

end TestTree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
