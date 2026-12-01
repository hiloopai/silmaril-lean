module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Defs

/-! # Request normal forms over declared-pure symbolic values

A head is a symbolic return, or an effectful request whose argument is a
symbolic value `Free`, followed by one head per reply shape. Declared-pure
calls never appear as requests: in a symbolic value they are application
nodes. Reply shapes extend the context by fresh atom slots, so an atomic
context stays atomic.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

/-- Rename the variables of a symbolic value. -/
def Free.rename {n m : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) m}
    (ρ : BoundCtx.Renaming Δ Δ') {A : Ty α} : Free Φ pe Δ A → Free Φ pe Δ' A
  | .var i a h => .var (ρ.toFun i) a ((ρ.typed i).trans h)
  | .unit => .unit
  | .pair a b => .pair (a.rename ρ) (b.rename ρ)
  | .inl a => .inl (a.rename ρ)
  | .inr b => .inr (b.rename ρ)
  | .app f hf prod a p x => .app f hf prod a p (x.rename ρ)

/-- A constructor tree over variables, as a symbolic value. -/
def Free.ofSymbol {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} :
    Symbol Δ A → Free Φ pe Δ A
  | .var i a h => .var i a h
  | .unit => .unit
  | .pair a b => .pair (Free.ofSymbol a) (Free.ofSymbol b)
  | .inl a => .inl (Free.ofSymbol a)
  | .inr b => .inr (Free.ofSymbol b)

/-- Request normal forms with symbolic arguments and returns. -/
inductive PHead (Φ : Type) [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε) :
    {n : Nat} → BoundCtx (Ty α) n → Ty α → Tm Empty Φ n → Type where
  | ret {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} (v : Free Φ pe Δ A) : PHead Φ pe Δ A v.term
  | request {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}
      (f : Φ) (hf : ¬ IsPure pe f) (argument : Free Φ pe Δ (instrSrc (τ := Ty α) f))
      {body : Tm Empty Φ (n + 1)}
      (typed : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) f)) body A)
      (next : (s : Shape (instrTrg (τ := Ty α) f)) → Tm Empty Φ (s.extend Δ).1)
      (heads : ∀ s, PHead Φ pe (s.extend Δ).2 A (next s))
      (replay : ∀ s, AbortEquiv pe Γ₀ (s.extend Δ).2 (s.open Δ body) (next s) A) :
      PHead Φ pe Δ A (.let₁ (.op f argument.term) body)

def PHead.typing {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} {t : Tm Empty Φ n} :
    PHead Φ pe Δ A t → Derivation Φ Γ₀ Δ t A
  | .ret v => v.derivation
  | .request _ _ arg typed _ _ _ => .let₁ (.op arg.derivation) typed

/-- Repaired replay to a head at purity test `pe`. -/
def PNormalizes (Φ : Type) [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε) {n : Nat}
    (Δ : BoundCtx (Ty α) n) (A : Ty α) (t : Tm Empty Φ n) : Prop :=
  ∃ u : Tm Empty Φ n, ∃ _ : PHead Φ pe Δ A u, AbortEquiv pe Γ₀ Δ t u A

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
