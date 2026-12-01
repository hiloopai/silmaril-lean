module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SegSpec.Defs

/-! # A syntax-directed fragment of loop-free LetCase terms

`Frag pe Γ t` says the LetCase term `t` over the bound context `Γ` is built
from:
- `ret`: a return, i.e. any pure term with product-free calls. This
  includes pure query blocks before the result.
- `case`: `case f(s) of inl ⇒ l | inr ⇒ r`, for a declared-pure `f` with a
  sum result and a symbolic argument `s`. The symbol may mention any atom
  slot of `Γ`, including payloads of earlier cases in the same segment.
- `req`: `let r = g(s) in k`, for an effectful `g` and a symbolic argument.
- `pairReq`: `let (x, y) = g(s) in k`, for an effectful `g` whose result is
  a product. The continuation is over the two components, so an atom
  component can key a later case or argue a later request.
- `reqSplit`: `let r = g(s) in let (x, y) = r in k`, the same request
  bound whole and then destructured, where `k` does not mention `r`.
- `sumReq`: `case g(s) of inl x ⇒ l | inr y ⇒ r`, for an effectful `g`
  whose result is a sum. The reply is observed once; each branch is over
  its payload, which may key a later case or argue a later request.
- `reqCase`: `let r = g(s) in case r of inl x ⇒ l | inr y ⇒ r'`, the same
  request bound whole and then inspected, where the branches do not mention
  `r`.
- `beta`: `let x = a in b`, for a pure `a`, read as `b[a/x]`.
- `bind`: `let x = m in k`, for a bound computation `m` (`Comp`): cases,
  requests, pair and sum requests, pure lets and nested binds, returning a
  symbol. The
  continuation `k` is any fragment term over `x`. Returns must be symbols:
  substituting a symbol for `x` keeps every key of `k` a symbol, which is
  why the bound result is restricted.
- `caseInl`, `caseInr`: a case on a statically built injection, read as a
  `let`.
- `pairLet`: `let (x, y) = (a, b) in k`, read as two `let`s.

Symbols are constructor trees (`unit`, pairs, injections) over atom slots.
Outside the fragment:
- a case scrutinee or request argument that is not `op f (symbol)`: a
  nested call `f(g(x))`, or a variable of sum or product type (other than a
  statically built injection), except a request reply inspected right after
  its request (`reqCase`);
- a bound computation returning a non-symbol, e.g. a pure call result, when
  the continuation would use it as a key or request argument;
- `let₂` of anything but a pair literal, a pair request, or a whole reply
  destructured right after its request; `let₂` of a reply that the
  continuation also uses whole; and `abort`;
- loops: this is LetCase, not LetIter.

`FragKit pe K` says every `ok` residual of the kit `K` is in the fragment.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Pure Tm)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Bound computations with symbolic returns. A computation tests pure
keys, issues requests, binds pure terms and other computations, and returns
a symbol of type `A`. -/
inductive Comp (pe : ε) : {n : Nat} → BoundCtx (Ty α) n → Ty α → Tm Empty Φ n → Prop where
  | ret {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (s : Symbol Γ A) : Comp pe Γ A s.term
  | case {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (f : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) f))
      {A₁ B₁ : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A₁ B₁) {l r : Tm Empty Φ (n + 1)} :
      IsPure pe f → Comp pe (Γ.snoc A₁) A l → Comp pe (Γ.snoc B₁) A r →
        Comp pe Γ A (.case (.op f s.term) l r)
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (g : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) g))
      {k : Tm Empty Φ (n + 1)} :
      ¬ IsPure pe g → Comp pe (Γ.snoc (instrTrg (τ := Ty α) g)) A k →
        Comp pe Γ A (.let₁ (.op g s.term) k)
  | beta {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {a : Tm Empty Φ n} {b : Tm Empty Φ (n + 1)} :
      Pure pe a → Comp pe Γ A (Tm.instantiate b a) → Comp pe Γ A (.let₁ a b)
  | bind {n : Nat} {Γ : BoundCtx (Ty α) n} {A A₁ : Ty α} {m : Tm Empty Φ n} {k : Tm Empty Φ (n + 1)} :
      Comp pe Γ A₁ m → Comp pe (Γ.snoc A₁) A k → Comp pe Γ A (.let₁ m k)
  | pairReq {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (g : Φ)
      (s : Symbol Γ (instrSrc (τ := Ty α) g)) {A₁ B₁ : Ty α}
      (htrg : instrTrg (τ := Ty α) g = .product A₁ B₁) {k : Tm Empty Φ (n + 2)} :
      ¬ IsPure pe g → Comp pe ((Γ.snoc A₁).snoc B₁) A k → Comp pe Γ A (.let₂ (.op g s.term) k)
  | sumReq {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (g : Φ)
      (s : Symbol Γ (instrSrc (τ := Ty α) g)) {A₁ B₁ : Ty α}
      (htrg : instrTrg (τ := Ty α) g = .coprod A₁ B₁) {l r : Tm Empty Φ (n + 1)} :
      ¬ IsPure pe g → Comp pe (Γ.snoc A₁) A l → Comp pe (Γ.snoc B₁) A r →
        Comp pe Γ A (.case (.op g s.term) l r)

/-- The syntax-directed fragment. -/
inductive Frag (pe : ε) : {n : Nat} → BoundCtx (Ty α) n → Tm Empty Φ n → Prop where
  | ret {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Φ n} :
      Pure pe t → ProdCalls (α := α) pe t → Frag pe Γ t
  | case {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) f))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) {l r : Tm Empty Φ (n + 1)} :
      IsPure pe f → Frag pe (Γ.snoc A) l → Frag pe (Γ.snoc B) r →
        Frag pe Γ (.case (.op f s.term) l r)
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) g))
      {k : Tm Empty Φ (n + 1)} :
      ¬ IsPure pe g → Frag pe (Γ.snoc (instrTrg (τ := Ty α) g)) k → Frag pe Γ (.let₁ (.op g s.term) k)
  | beta {n : Nat} {Γ : BoundCtx (Ty α) n} {a : Tm Empty Φ n} {b : Tm Empty Φ (n + 1)} :
      Pure pe a → Frag pe Γ (Tm.instantiate b a) → Frag pe Γ (.let₁ a b)
  | bind {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {m : Tm Empty Φ n} {k : Tm Empty Φ (n + 1)} :
      Comp pe Γ A m → Frag pe (Γ.snoc A) k → Frag pe Γ (.let₁ m k)
  | caseInl {n : Nat} {Γ : BoundCtx (Ty α) n} {a : Tm Empty Φ n} {l r : Tm Empty Φ (n + 1)} :
      Frag pe Γ (.let₁ a l) → Frag pe Γ (.case (.inl a) l r)
  | caseInr {n : Nat} {Γ : BoundCtx (Ty α) n} {a : Tm Empty Φ n} {l r : Tm Empty Φ (n + 1)} :
      Frag pe Γ (.let₁ a r) → Frag pe Γ (.case (.inr a) l r)
  | pairLet {n : Nat} {Γ : BoundCtx (Ty α) n} {a b : Tm Empty Φ n} {k : Tm Empty Φ (n + 2)} :
      Frag pe Γ (.let₁ a (.let₁ (Tm.lift b) k)) → Frag pe Γ (.let₂ (.pair a b) k)
  | pairReq {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) g))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) g = .product A B) {k : Tm Empty Φ (n + 2)} :
      ¬ IsPure pe g → Frag pe ((Γ.snoc A).snoc B) k → Frag pe Γ (.let₂ (.op g s.term) k)
  | reqSplit {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) g))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) g = .product A B) {k : Tm Empty Φ (n + 2)} :
      ¬ IsPure pe g → Frag pe ((Γ.snoc A).snoc B) k →
        Frag pe Γ (.let₁ (.op g s.term) (.let₂ (.bv 0) (Tm.underTwoBinders k)))
  | sumReq {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) g))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) g = .coprod A B) {l r : Tm Empty Φ (n + 1)} :
      ¬ IsPure pe g → Frag pe (Γ.snoc A) l → Frag pe (Γ.snoc B) r →
        Frag pe Γ (.case (.op g s.term) l r)
  | reqCase {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) g))
      {A B : Ty α} (htrg : instrTrg (τ := Ty α) g = .coprod A B) {l r : Tm Empty Φ (n + 1)} :
      ¬ IsPure pe g → Frag pe (Γ.snoc A) l → Frag pe (Γ.snoc B) r →
        Frag pe Γ (.let₁ (.op g s.term) (.case (.bv 0) (Tm.underBinder l) (Tm.underBinder r)))

/-- Every `ok` residual of the kit is in the fragment. -/
def FragKit (pe : ε) {C : Ty α} (K : LeafKit Φ C) : Prop :=
  ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} (x : K.Leaf Γ), K.ok x → Frag pe Γ (K.term x)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
