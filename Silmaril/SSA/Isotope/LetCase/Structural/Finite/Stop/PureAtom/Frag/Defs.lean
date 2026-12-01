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
- `beta`: `let x = a in b`, for a pure `a`, read as `b[a/x]`.

Symbols are constructor trees (`unit`, pairs, injections) over atom slots.
Outside the fragment:
- a case scrutinee or request argument that is not `op f (symbol)`, e.g. a
  nested call `f(g(x))`, a variable of sum or product type, or a
  computation;
- `let₂`, `abort`, and a `let` binding a computation other than a request
  call or a pure term;
- loops: this is LetCase, not LetIter.

`FragKit pe K` says every `ok` residual of the kit `K` is in the fragment.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Pure Tm)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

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

/-- Every `ok` residual of the kit is in the fragment. -/
def FragKit (pe : ε) {C : Ty α} (K : LeafKit Φ C) : Prop :=
  ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} (x : K.Leaf Γ), K.ok x → Frag pe Γ (K.term x)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
