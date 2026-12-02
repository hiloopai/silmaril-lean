module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Defs

/-! # Shape trees with uniformly dispatched tests

`DispTree` is `ShapeTree` with one change: a test `case f(arg) of …` of a
declared-pure `f : A + B` dispatches both payloads by shape,

  `case f(arg) of inl x ⇒ dispatch x at s ⇒ l s | inr y ⇒ dispatch y at s ⇒ r s`,

one child tree per shape of `A` and per shape of `B`. Payloads of any finite
type (pairs, nested sums, atoms, unit) are therefore inspected by the tree,
and a later test of the same call can be answered by the whole tagged shape
symbol of the branch taken. For an atom or unit payload the dispatch has a
single shape, so these tests subsume `ShapeTree.node`. Requests have
shape-dispatched replies, and their argument is any term that is a canonical
symbolic value (`Free`): constructors over variables and atom projections of
product-valued pure calls (`OpsOK`), e.g. `send(f(x))` for a declared-pure
atom-valued `f`. Test keys are calls on such canonical arguments too, e.g.
`case test(hash(x))`. Leaves are bodies of pure queries.

A pure dispatch `ptest` is `let y = f(arg) in dispatch y at s ⇒ k s` for a
declared-pure `f` whose result is not product-generated (e.g.
`atom × (atom + unit)`): one child per shape of the whole result, so a later
query of the same call is answered by the whole shape symbol.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (HasType Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {C : Ty α}

/-- Shape-dispatched tests, shape-dispatched requests and returns. -/
inductive DispTree (Φ : Type) [HasTy Φ (Ty α)] : {n : Nat} → BoundCtx (Ty α) n → Type where
  | leaf {n : Nat} {Δ : BoundCtx (Ty α) n} : DispTree Φ Δ
  | test {n : Nat} {Δ : BoundCtx (Ty α) n} (f : Φ) (arg : Tm Empty Φ n)
      (harg : HasType Φ Γ₀ Δ arg (instrSrc (τ := Ty α) f)) {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B)
      (l : (s : Shape A) → DispTree Φ (s.extend Δ).2) (r : (s : Shape B) → DispTree Φ (s.extend Δ).2) :
      DispTree Φ Δ
  | req {n : Nat} {Δ : BoundCtx (Ty α) n} (g : Φ) (a : Tm Empty Φ n)
      (ha : HasType Φ Γ₀ Δ a (instrSrc (τ := Ty α) g))
      (k : (s : Shape (instrTrg (τ := Ty α) g)) → DispTree Φ (s.extend Δ).2) : DispTree Φ Δ
  | ptest {n : Nat} {Δ : BoundCtx (Ty α) n} (f : Φ) (arg : Tm Empty Φ n)
      (harg : HasType Φ Γ₀ Δ arg (instrSrc (τ := Ty α) f))
      (k : (s : Shape (instrTrg (τ := Ty α) f)) → DispTree Φ (s.extend Δ).2) : DispTree Φ Δ

namespace DispTree

/-- One leaf body for every leaf of the tree. -/
def Fill : {n : Nat} → {Δ : BoundCtx (Ty α) n} → DispTree Φ Δ → Ty α → Type
  | _, Δ, .leaf, C => LeafFill Φ Δ C
  | _, _, .test _ _ _ _ l r, C => ((s : Shape _) → (l s).Fill C) × ((s : Shape _) → (r s).Fill C)
  | _, _, .req _ _ _ k, C => (s : Shape _) → (k s).Fill C
  | _, _, .ptest _ _ _ k, C => (s : Shape _) → (k s).Fill C

/-- The program of a filled tree. -/
def term : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : DispTree Φ Δ) → {C : Ty α} →
    T.Fill C → Tm Empty Φ n
  | _, _, .leaf, _, F => bindQueries F.q F.body
  | _, Δ, .test f arg _ (A := A) (B := B) _ l r, _, F =>
      .case (.op f arg) (Shape.disp A Δ (fun s => (l s).term (F.1 s)))
        (Shape.disp B Δ (fun s => (r s).term (F.2 s)))
  | _, Δ, .req g a _ k, _, F => .let₁ (.op g a) (Shape.disp _ Δ (fun s => (k s).term (F s)))
  | _, Δ, .ptest f arg _ k, _, F => .let₁ (.op f arg) (Shape.disp _ Δ (fun s => (k s).term (F s)))

/-- Tests are declared pure and requests effectful. -/
def OpsOK (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → DispTree Φ Δ → Prop
  | _, _, .leaf => True
  | _, Δ, .test f arg _ _ l r => IsPure pe f ∧ (∃ v : Free Φ pe Δ (instrSrc (τ := Ty α) f), v.term = arg) ∧
      (∀ s, (l s).OpsOK pe) ∧ ∀ s, (r s).OpsOK pe
  | _, Δ, .req g a _ k => ¬ IsPure pe g ∧ (∃ v : Free Φ pe Δ (instrSrc (τ := Ty α) g), v.term = a) ∧
      ∀ s, (k s).OpsOK pe
  | _, Δ, .ptest f arg _ k => IsPure pe f ∧ ¬ ProdTy (instrTrg (τ := Ty α) f) ∧
      (∃ v : Free Φ pe Δ (instrSrc (τ := Ty α) f), v.term = arg) ∧ ∀ s, (k s).OpsOK pe

/-- Every leaf is a return. -/
def RetOK (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : DispTree Φ Δ) → T.Fill C → Prop
  | _, _, .leaf, F => RetLeaf pe F
  | _, _, .test _ _ _ _ l r, F => (∀ s, (l s).RetOK pe (F.1 s)) ∧ ∀ s, (r s).RetOK pe (F.2 s)
  | _, _, .req _ _ _ k, F => ∀ s, (k s).RetOK pe (F s)
  | _, _, .ptest _ _ _ k, F => ∀ s, (k s).RetOK pe (F s)

end DispTree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
