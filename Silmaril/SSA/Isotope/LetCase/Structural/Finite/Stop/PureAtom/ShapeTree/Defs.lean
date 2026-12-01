module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeClosure.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Defs

/-! # Shape trees

A `ShapeTree Φ Γ` is a program of fixed pure case tests and effectful
requests with replies of any finite type, in any finite interleaving:
- `leaf`: a return (its body is given by the fill);
- `node f arg l r`: `case f(arg) of inl x ⇒ l | inr y ⇒ r`, a test on a
  symbolic key, declared pure;
- `req g a k`: `r ← g(a); disp r`, an effectful request whose reply is
  dispatched by its outer shape (`Shape.disp`); at each shape `s` the
  program continues with `k s` over the shape's fresh atom slots.

One request node covers whole, product, sum and nested replies alike: a
pair or sum reply is a reply whose shapes are pairs or injections. A reply
type without shapes (it contains an unavoidable `empty`) has a request with
no continuation.

`ShapeSrc pe Γ t` is a syntax-directed witness that a source term `t`
compiles to a shape tree: returns, pure tests on symbolic keys, effectful
requests `r ← g(s); k` whose continuation is again a witness at every reply
shape (`s.open Γ k`), and the beta steps that reduce the inspections of a
shape's value (`let` of a pure term, `case` of a built injection, `let₂` of a
built pair).
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Pure Tm)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {C : Ty α}

/-- Tests, shape-dispatched requests and returns. -/
inductive ShapeTree (Φ : Type) [HasTy Φ (Ty α)] : {n : Nat} → BoundCtx (Ty α) n → Type where
  | leaf {n : Nat} {Δ : BoundCtx (Ty α) n} : ShapeTree Φ Δ
  | node {n : Nat} {Δ : BoundCtx (Ty α) n} (f : Φ) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B)
      (l : ShapeTree Φ (Δ.snoc A)) (r : ShapeTree Φ (Δ.snoc B)) : ShapeTree Φ Δ
  | req {n : Nat} {Δ : BoundCtx (Ty α) n} (g : Φ) (a : Symbol Δ (instrSrc (τ := Ty α) g))
      (k : (s : Shape (instrTrg (τ := Ty α) g)) → ShapeTree Φ (s.extend Δ).2) : ShapeTree Φ Δ

namespace ShapeTree

/-- One leaf body for every leaf of the tree. -/
def Fill : {n : Nat} → {Δ : BoundCtx (Ty α) n} → ShapeTree Φ Δ → Ty α → Type
  | _, Δ, .leaf, C => LeafFill Φ Δ C
  | _, _, .node _ _ _ l r, C => l.Fill C × r.Fill C
  | _, _, .req _ _ k, C => (s : Shape _) → (k s).Fill C

/-- The program of a filled tree. -/
def term : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : ShapeTree Φ Δ) → {C : Ty α} →
    T.Fill C → Tm Empty Φ n
  | _, _, .leaf, _, F => bindQueries F.q F.body
  | _, _, .node f arg _ l r, _, F => .case (.op f arg.term) (l.term F.1) (r.term F.2)
  | _, Δ, .req g a k, _, F => .let₁ (.op g a.term) (Shape.disp _ Δ (fun s => (k s).term (F s)))

/-- Tests are declared pure and requests effectful. -/
def OpsOK (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → ShapeTree Φ Δ → Prop
  | _, _, .leaf => True
  | _, _, .node f _ _ l r => IsPure pe f ∧ l.OpsOK pe ∧ r.OpsOK pe
  | _, _, .req g _ k => ¬ IsPure pe g ∧ ∀ s, (k s).OpsOK pe

/-- Every leaf is a return. -/
def RetOK (pe : ε) : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (T : ShapeTree Φ Δ) → T.Fill C → Prop
  | _, _, .leaf, F => RetLeaf pe F
  | _, _, .node _ _ _ l r, F => l.RetOK pe F.1 ∧ r.RetOK pe F.2
  | _, _, .req _ _ k, F => ∀ s, (k s).RetOK pe (F s)

end ShapeTree

/-- Source terms that compile to shape trees. -/
inductive ShapeSrc (pe : ε) : {n : Nat} → BoundCtx (Ty α) n → Tm Empty Φ n → Prop where
  | ret {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Φ n} :
      Pure pe t → ProdCalls (α := α) pe t → ShapeSrc pe Γ t
  | case {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) f))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) {l r : Tm Empty Φ (n + 1)} :
      IsPure pe f → ShapeSrc pe (Γ.snoc A) l → ShapeSrc pe (Γ.snoc B) r →
        ShapeSrc pe Γ (.case (.op f s.term) l r)
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) g))
      {k : Tm Empty Φ (n + 1)} : ¬ IsPure pe g →
      (∀ sh : Shape (instrTrg (τ := Ty α) g), ShapeSrc pe (sh.extend Γ).2 (sh.open Γ k)) →
        ShapeSrc pe Γ (.let₁ (.op g s.term) k)
  | beta {n : Nat} {Γ : BoundCtx (Ty α) n} {a : Tm Empty Φ n} {b : Tm Empty Φ (n + 1)} :
      Pure pe a → ShapeSrc pe Γ (Tm.instantiate b a) → ShapeSrc pe Γ (.let₁ a b)
  | caseInl {n : Nat} {Γ : BoundCtx (Ty α) n} {a : Tm Empty Φ n} {l r : Tm Empty Φ (n + 1)} :
      ShapeSrc pe Γ (.let₁ a l) → ShapeSrc pe Γ (.case (.inl a) l r)
  | caseInr {n : Nat} {Γ : BoundCtx (Ty α) n} {a : Tm Empty Φ n} {l r : Tm Empty Φ (n + 1)} :
      ShapeSrc pe Γ (.let₁ a r) → ShapeSrc pe Γ (.case (.inr a) l r)
  | pairLet {n : Nat} {Γ : BoundCtx (Ty α) n} {a b : Tm Empty Φ n} {k : Tm Empty Φ (n + 2)} :
      ShapeSrc pe Γ (.let₁ a (.let₁ (Tm.lift b) k)) → ShapeSrc pe Γ (.let₂ (.pair a b) k)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
