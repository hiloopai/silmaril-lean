module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Defs
public import Silmaril.SSA.Isotope.LetCase.Categorical.Defs

/-! # Finite Boolean query trees

A Boolean query is a pure term of type `unit + unit`. A query tree over `k`
query keys branches on keys and ends in leaves. Its raw term `QTree.raw` cases
directly on the query terms. Its body `QTree.body` cases on `k` Boolean slots
appended to the context. Substituting the queries into the slots gives the raw
term back, and substituting literals evaluates the body to a selected leaf.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool

open LocallyNameless (Derivation HasType Tm)
open Reply (Γ₀)

variable {α Φ : Type}

/-- The Boolean type `unit + unit`. -/
abbrev boolTy : Ty α := .coprod .unit .unit

/-- The literal of a Boolean: `inl ()` for `true`, `inr ()` for `false`. -/
def lit {n : Nat} (b : Bool) : Tm Empty Φ n := if b then .inl .unit else .inr .unit

/-- Append `k` Boolean slots; slot `0` is the newest. -/
def boolCtx {n : Nat} (Δ : BoundCtx (Ty α) n) : (k : Nat) → BoundCtx (Ty α) (n + k)
  | 0 => Δ
  | k + 1 => (boolCtx Δ k).snoc boolTy

/-- The slot of key `i`. -/
def keySlot {n k : Nat} (i : Fin k) : Fin (n + k) := ⟨i, by omega⟩

/-- Weaken a term past the `k` Boolean slots. -/
def liftK {n : Nat} (k : Nat) (t : Tm Empty Φ n) : Tm Empty Φ (n + k) :=
  t.rename (fun j => ⟨j + k, by omega⟩)

/-- Replace each Boolean slot by a literal. -/
def litSubst {n : Nat} : {k : Nat} → (Fin k → Bool) → Fin (n + k) → Tm Empty Φ n
  | 0, _ => Tm.bv
  | _ + 1, σ => Fin.cases (lit (σ 0)) (litSubst (fun j => σ j.succ))

/-- Replace each Boolean slot by its query. -/
def querySubst {n : Nat} : {k : Nat} → (Fin k → Tm Empty Φ n) → Fin (n + k) → Tm Empty Φ n
  | 0, _ => Tm.bv
  | _ + 1, qs => Fin.cases (qs 0) (querySubst (fun j => qs j.succ))

/-- A finite decision tree over `k` Boolean keys. -/
inductive QTree (k : Nat) (L : Type) where
  | leaf (x : L)
  | node (i : Fin k) (l r : QTree k L)

namespace QTree

variable {k : Nat} {L : Type}

/-- The leaf selected by an assignment of the keys. -/
def select (σ : Fin k → Bool) : QTree k L → L
  | .leaf x => x
  | .node i l r => if σ i then l.select σ else r.select σ

def map {M : Type} (g : L → M) : QTree k L → QTree k M
  | .leaf x => .leaf (g x)
  | .node i l r => .node i (l.map g) (r.map g)

/-- Case directly on the query terms. -/
def raw {n : Nat} (qs : Fin k → Tm Empty Φ n) : QTree k (Tm Empty Φ n) → Tm Empty Φ n
  | .leaf t => t
  | .node i l r => .case (qs i) (l.raw qs).lift (r.raw qs).lift

/-- Case on the Boolean slots. -/
def body {n : Nat} : QTree k (Tm Empty Φ n) → Tm Empty Φ (n + k)
  | .leaf t => liftK k t
  | .node i l r => .case (.bv (keySlot i)) l.body.lift r.body.lift

/-- Every leaf has type `A` at `Δ`. -/
def Typed [HasTy Φ (Ty α)] {n : Nat} (Δ : BoundCtx (Ty α) n) (A : Ty α) :
    QTree k (Tm Empty Φ n) → Prop
  | .leaf t => HasType Φ Γ₀ Δ t A
  | .node _ l r => l.Typed Δ A ∧ r.Typed Δ A

end QTree

section Queries

variable [HasTy Φ (Ty α)] {n k : Nat} {Δ : BoundCtx (Ty α) n}

/-- Boolean queries `f i (arg i)` on symbolic constructor arguments. -/
def queryTerm (f : Fin k → Φ) (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i)))
    (i : Fin k) : Tm Empty Φ n :=
  .op (f i) (arg i).term

def queryDerivation (f : Fin k → Φ) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i))) (i : Fin k) :
    Derivation Φ Γ₀ Δ (queryTerm f arg i) boolTy :=
  opDerivation (htrg i) (arg i).derivation

/-- The raw tree of symbolic-value leaves. -/
def symRaw (f : Fin k → Φ) (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i)))
    {A : Ty α} (T : QTree k (Symbol Δ A)) : Tm Empty Φ n :=
  (T.map (fun v => v.term)).raw (queryTerm f arg)

def symRawDerivation (f : Fin k → Φ) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i))) {A : Ty α} :
    (T : QTree k (Symbol Δ A)) → Derivation Φ Γ₀ Δ (symRaw f arg T) A
  | .leaf v => v.derivation
  | .node i l r => .case (queryDerivation f htrg arg i)
      ((symRawDerivation f htrg arg l).rename (BoundCtx.Renaming.succ Δ .unit))
      ((symRawDerivation f htrg arg r).rename (BoundCtx.Renaming.succ Δ .unit))

end Queries

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool
