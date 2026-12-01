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

`ShapeSrc pe Γ C t` is a typed syntax-directed witness that a source term
`t : C` compiles to a shape tree: returns, pure tests on symbolic keys,
effectful requests `r ← g(s); k` whose continuation is again a witness at
every reply shape (`s.open Γ k`), the beta steps that reduce the inspections
of a shape's value (`let` of a pure term, `case` of a built injection, `let₂`
of a built pair), and sequencing `let x = m in k`, where `m` is a returning
computation (`ShapeComp`) and `k` is a witness at every shape of the bound
value.

Two rules cover `abort`. `abort m` aborts on a computation `m` of type
`empty` (a `ShapeComp`): its tests and requests are kept, it is read as
`let x = m in abort x`, and no continuation follows, since `empty` has no
shape. `dead` covers any typed term, including `abort x`, over a context
with a slot of type `empty`: no environment reaches it.

`pureBind` binds the result of a declared-pure call `f(s)` whose type is a
sum of two simple summands (atoms or unit, e.g. a Boolean `unit + unit`):
`let b = f(s) in k`, with `k` a witness at every shape of the result. The
bound value may be passed to later requests or inspected; it compiles to the
ordinary test node on the key `f(s)`, so later calls of `f(s)` are the same
pinned key and stay correlated with `b`. No new pure choice is made and no
effect is moved.

`pureReuse` lets the continuation of a bound pure call `let b = f(s) in k`
call `f(s)` again anywhere, e.g. as a request argument after effects: `k` is
`K` with a hole filled by `f(s)`, read as the same `K` with the hole filled
by `b`. The repeated call is the bound value, not a new pure choice.

`ShapeComp pe Γ A m` is the same for computations returning a symbol of type
`A` (constructor trees over atom slots, e.g. a pair or injection built from
nested reply payloads), or a bare effectful call `g(s)` returning its whole
reply, with nested sequencing. Typing premises are part of
the witnesses: a returned injection fixes only one summand, so the bound
type `A` is recorded where it is chosen.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (HasType Pure Tm)
open Reply (Γ₀)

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

/-- An atom or unit: a summand whose only shape needs at most one slot. -/
def Simple : Ty α → Prop
  | .base _ => True
  | .unit => True
  | _ => False

/-- Returning computations with shape requests. -/
inductive ShapeComp (pe : ε) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Tm Empty Φ n → Prop where
  | ret {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (v : Symbol Γ A) : ShapeComp pe Γ A v.term
  | case {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (f : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) f))
      {A₁ B₁ : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A₁ B₁) {l r : Tm Empty Φ (n + 1)} :
      IsPure pe f → ShapeComp pe (Γ.snoc A₁) A l → ShapeComp pe (Γ.snoc B₁) A r →
        ShapeComp pe Γ A (.case (.op f s.term) l r)
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (g : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) g))
      {k : Tm Empty Φ (n + 1)} : ¬ IsPure pe g →
      HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) k A →
      (∀ sh : Shape (instrTrg (τ := Ty α) g), ShapeComp pe (sh.extend Γ).2 A (sh.open Γ k)) →
        ShapeComp pe Γ A (.let₁ (.op g s.term) k)
  | beta {n : Nat} {Γ : BoundCtx (Ty α) n} {A A₁ : Ty α} {a : Tm Empty Φ n} {b : Tm Empty Φ (n + 1)} :
      Pure pe a → HasType Φ Γ₀ Γ a A₁ → HasType Φ Γ₀ (Γ.snoc A₁) b A →
        ShapeComp pe Γ A (Tm.instantiate b a) → ShapeComp pe Γ A (.let₁ a b)
  | caseInl {n : Nat} {Γ : BoundCtx (Ty α) n} {A A₁ B₁ : Ty α} {a : Tm Empty Φ n}
      {l r : Tm Empty Φ (n + 1)} : HasType Φ Γ₀ Γ a A₁ → HasType Φ Γ₀ (Γ.snoc A₁) l A →
      HasType Φ Γ₀ (Γ.snoc B₁) r A → ShapeComp pe Γ A (.let₁ a l) → ShapeComp pe Γ A (.case (.inl a) l r)
  | caseInr {n : Nat} {Γ : BoundCtx (Ty α) n} {A A₁ B₁ : Ty α} {a : Tm Empty Φ n}
      {l r : Tm Empty Φ (n + 1)} : HasType Φ Γ₀ Γ a B₁ → HasType Φ Γ₀ (Γ.snoc A₁) l A →
      HasType Φ Γ₀ (Γ.snoc B₁) r A → ShapeComp pe Γ A (.let₁ a r) → ShapeComp pe Γ A (.case (.inr a) l r)
  | pairLet {n : Nat} {Γ : BoundCtx (Ty α) n} {A A₁ B₁ : Ty α} {a b : Tm Empty Φ n}
      {k : Tm Empty Φ (n + 2)} : HasType Φ Γ₀ Γ a A₁ → HasType Φ Γ₀ Γ b B₁ →
      HasType Φ Γ₀ ((Γ.snoc A₁).snoc B₁) k A → ShapeComp pe Γ A (.let₁ a (.let₁ (Tm.lift b) k)) →
        ShapeComp pe Γ A (.let₂ (.pair a b) k)
  | bind {n : Nat} {Γ : BoundCtx (Ty α) n} {A A₁ : Ty α} {m : Tm Empty Φ n} {k : Tm Empty Φ (n + 1)} :
      ShapeComp pe Γ A₁ m → HasType Φ Γ₀ (Γ.snoc A₁) k A →
      (∀ sh : Shape A₁, ShapeComp pe (sh.extend Γ).2 A (sh.open Γ k)) → ShapeComp pe Γ A (.let₁ m k)
  | op {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) g)) :
      ¬ IsPure pe g → ShapeComp pe Γ (instrTrg (τ := Ty α) g) (.op g s.term)
  | pureBind {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (f : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) f))
      {A₁ B₁ : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A₁ B₁) {k : Tm Empty Φ (n + 1)} :
      IsPure pe f → Simple A₁ → Simple B₁ → HasType Φ Γ₀ (Γ.snoc (.coprod A₁ B₁)) k A →
      (∀ sh : Shape (.coprod A₁ B₁), ShapeComp pe (sh.extend Γ).2 A (sh.open Γ k)) →
        ShapeComp pe Γ A (.let₁ (.op f s.term) k)
  | pureReuse {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (f : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) f))
      {K : Tm Empty Φ (n + 2)} : IsPure pe f →
      HasType Φ Γ₀ ((Γ.snoc (instrTrg (τ := Ty α) f)).snoc (instrTrg (τ := Ty α) f)) K A →
      ShapeComp pe Γ A (.let₁ (.op f s.term) (K.instantiate (.bv 0))) →
        ShapeComp pe Γ A (.let₁ (.op f s.term) (K.instantiate (Tm.op f s.term).lift))
  | abort {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {m : Tm Empty Φ n} :
      ShapeComp pe Γ .empty m → ShapeComp pe Γ A (.abort m)
  | dead {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {t : Tm Empty Φ n} (i : Fin n) :
      Γ.get i = .empty → HasType Φ Γ₀ Γ t A → ShapeComp pe Γ A t

/-- Source terms that compile to shape trees. -/
inductive ShapeSrc (pe : ε) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Tm Empty Φ n → Prop where
  | ret {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} {t : Tm Empty Φ n} : HasType Φ Γ₀ Γ t C →
      Pure pe t → ProdCalls (α := α) pe t → ShapeSrc pe Γ C t
  | case {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} (f : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) f))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) {l r : Tm Empty Φ (n + 1)} :
      IsPure pe f → ShapeSrc pe (Γ.snoc A) C l → ShapeSrc pe (Γ.snoc B) C r →
        ShapeSrc pe Γ C (.case (.op f s.term) l r)
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} (g : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) g))
      {k : Tm Empty Φ (n + 1)} : ¬ IsPure pe g →
      HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) k C →
      (∀ sh : Shape (instrTrg (τ := Ty α) g), ShapeSrc pe (sh.extend Γ).2 C (sh.open Γ k)) →
        ShapeSrc pe Γ C (.let₁ (.op g s.term) k)
  | beta {n : Nat} {Γ : BoundCtx (Ty α) n} {C A : Ty α} {a : Tm Empty Φ n} {b : Tm Empty Φ (n + 1)} :
      Pure pe a → HasType Φ Γ₀ Γ a A → HasType Φ Γ₀ (Γ.snoc A) b C →
        ShapeSrc pe Γ C (Tm.instantiate b a) → ShapeSrc pe Γ C (.let₁ a b)
  | caseInl {n : Nat} {Γ : BoundCtx (Ty α) n} {C A B : Ty α} {a : Tm Empty Φ n}
      {l r : Tm Empty Φ (n + 1)} : HasType Φ Γ₀ Γ a A → HasType Φ Γ₀ (Γ.snoc A) l C →
      HasType Φ Γ₀ (Γ.snoc B) r C → ShapeSrc pe Γ C (.let₁ a l) → ShapeSrc pe Γ C (.case (.inl a) l r)
  | caseInr {n : Nat} {Γ : BoundCtx (Ty α) n} {C A B : Ty α} {a : Tm Empty Φ n}
      {l r : Tm Empty Φ (n + 1)} : HasType Φ Γ₀ Γ a B → HasType Φ Γ₀ (Γ.snoc A) l C →
      HasType Φ Γ₀ (Γ.snoc B) r C → ShapeSrc pe Γ C (.let₁ a r) → ShapeSrc pe Γ C (.case (.inr a) l r)
  | pairLet {n : Nat} {Γ : BoundCtx (Ty α) n} {C A B : Ty α} {a b : Tm Empty Φ n}
      {k : Tm Empty Φ (n + 2)} : HasType Φ Γ₀ Γ a A → HasType Φ Γ₀ Γ b B →
      HasType Φ Γ₀ ((Γ.snoc A).snoc B) k C → ShapeSrc pe Γ C (.let₁ a (.let₁ (Tm.lift b) k)) →
        ShapeSrc pe Γ C (.let₂ (.pair a b) k)
  | bind {n : Nat} {Γ : BoundCtx (Ty α) n} {C A : Ty α} {m : Tm Empty Φ n} {k : Tm Empty Φ (n + 1)} :
      ShapeComp pe Γ A m → HasType Φ Γ₀ (Γ.snoc A) k C →
      (∀ sh : Shape A, ShapeSrc pe (sh.extend Γ).2 C (sh.open Γ k)) → ShapeSrc pe Γ C (.let₁ m k)
  | pureBind {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} (f : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) f))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) {k : Tm Empty Φ (n + 1)} :
      IsPure pe f → Simple A → Simple B → HasType Φ Γ₀ (Γ.snoc (.coprod A B)) k C →
      (∀ sh : Shape (.coprod A B), ShapeSrc pe (sh.extend Γ).2 C (sh.open Γ k)) →
        ShapeSrc pe Γ C (.let₁ (.op f s.term) k)
  | pureReuse {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} (f : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) f))
      {K : Tm Empty Φ (n + 2)} : IsPure pe f →
      HasType Φ Γ₀ ((Γ.snoc (instrTrg (τ := Ty α) f)).snoc (instrTrg (τ := Ty α) f)) K C →
      ShapeSrc pe Γ C (.let₁ (.op f s.term) (K.instantiate (.bv 0))) →
        ShapeSrc pe Γ C (.let₁ (.op f s.term) (K.instantiate (Tm.op f s.term).lift))
  | abort {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} {m : Tm Empty Φ n} :
      ShapeComp pe Γ .empty m → ShapeSrc pe Γ C (.abort m)
  | dead {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} {t : Tm Empty Φ n} (i : Fin n) :
      Γ.get i = .empty → HasType Φ Γ₀ Γ t C → ShapeSrc pe Γ C t

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
