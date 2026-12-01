module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Defs
public import Silmaril.SSA.Isotope.LetCase.AbortSequence.Thms

/-! # Requests with possibly empty replies in native LetCase

Types may contain atoms `base a`. Every primitive is effectful, and argument
and reply types are arbitrary, so a request may have an empty reply. Its
continuation is then unreachable, but the request itself is still performed.

The equations are the opt-in `AbortEquiv false`: the native theory with typed
empty sequencing. The separating model records every completed exchange in
order, as the existing ordered trace model does, and in addition reports each
request as a pending observation. A request with an empty reply is therefore
still observed. Atoms denote natural numbers.

Values in normal forms are symbolic: constructor trees whose atom leaves are
bound variables of atom type. At an atomic context, the canonical environment
gives every slot its own index, so distinct variables stay distinct.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open LetSeq.StraightLine.Structural (Log Event)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open scoped LetSeq.StraightLine.Structural

/-- Values of the separating model: atoms are natural numbers. -/
abbrev Val (α : Type) := LetSeq.StraightLine.Structural.Value (α := α)

variable {α Φ : Type} [HasTy Φ (Ty α)]

/-- A request: a generator and its argument value. -/
structure Call (α Φ : Type) [HasTy Φ (Ty α)] where
  generator : Φ
  argument : Val α (instrSrc (τ := Ty α) generator)

/-- Ordered completed exchanges, each run possibly ending at a pending request. -/
abbrev Obs (α Φ : Type) [HasTy Φ (Ty α)] := Tagged (Log α Φ) (Call α Φ)

/-- A request may stay pending, or complete with any reply of its type. -/
def pendingModel : Isotope.Semantics.InstructionModel (Val α) Φ (Obs α Φ) where
  eval f x := Tagged.ofOutcomes
    (insert (.error ⟨f, x⟩, 1) (Set.range fun y => (.ok y, FreeMonoid.of ⟨f, x, y⟩)))

/-- Run an exact derivation in the pending-request model. -/
def prun {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (ρ : Isotope.Semantics.BoundEnv (Val α) β) :
    Obs α Φ (Val α A) :=
  d.denote (Val α) pendingModel (fun x => x.elim) ρ

/-- Types without atoms. -/
def AtomFree : Ty α → Prop
  | .base _ => False
  | .product A B => AtomFree A ∧ AtomFree B
  | .unit => True
  | .coprod A B => AtomFree A ∧ AtomFree B
  | .empty => True

/-- Every reply type is atom-free. Completeness no longer needs this; it is
kept for the statements of the atom-free-reply slice. -/
def RepliesAtomFree (α Φ : Type) [HasTy Φ (Ty α)] : Prop :=
  ∀ f : Φ, AtomFree (instrTrg (τ := Ty α) f)

/-- Every slot of the context is an atom. -/
def Atomic {n : Nat} (Δ : BoundCtx (Ty α) n) : Prop :=
  ∀ i : Fin n, ∃ a : α, Δ.get i = .base a

/-- An atomic prefix followed by atom-free slots. -/
inductive Layered : {n : Nat} → BoundCtx (Ty α) n → Prop where
  | atomic {n : Nat} {Δ : BoundCtx (Ty α) n} (h : Atomic Δ) : Layered Δ
  | snoc {n : Nat} {β : BoundCtx (Ty α) n} {X : Ty α} (h : Layered β) (hX : AtomFree X) :
      Layered (β.snoc X)

/-- Closed constructor values. -/
inductive Literal : Ty α → Type where
  | unit : Literal .unit
  | pair {A B : Ty α} : Literal A → Literal B → Literal (.product A B)
  | inl {A B : Ty α} : Literal A → Literal (.coprod A B)
  | inr {A B : Ty α} : Literal B → Literal (.coprod A B)

def Literal.term {n : Nat} {A : Ty α} : Literal A → Tm Empty Φ n
  | .unit => .unit
  | .pair a b => .pair (a.term) (b.term)
  | .inl a => .inl a.term
  | .inr b => .inr b.term

def Literal.derivation {n : Nat} {β : BoundCtx (Ty α) n} {A : Ty α} :
    (v : Literal A) → Derivation Φ Γ₀ β (v.term (Φ := Φ)) A
  | .unit => .unit
  | .pair a b => .pair a.derivation b.derivation
  | .inl a => .inl a.derivation
  | .inr b => .inr b.derivation

def Literal.value {A : Ty α} : Literal A → Val α A
  | .unit => PUnit.unit
  | .pair a b => (a.value, b.value)
  | .inl a => Sum.inl a.value
  | .inr b => Sum.inr b.value

/-- Symbolic values: constructor trees whose atom leaves are bound variables. -/
inductive Symbol {n : Nat} (Δ : BoundCtx (Ty α) n) : Ty α → Type where
  | var (i : Fin n) (a : α) (h : Δ.get i = .base a) : Symbol Δ (.base a)
  | unit : Symbol Δ .unit
  | pair {A B : Ty α} : Symbol Δ A → Symbol Δ B → Symbol Δ (.product A B)
  | inl {A B : Ty α} : Symbol Δ A → Symbol Δ (.coprod A B)
  | inr {A B : Ty α} : Symbol Δ B → Symbol Δ (.coprod A B)

def Symbol.term {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} : Symbol Δ A → Tm Empty Φ n
  | .var i _ _ => .bv i
  | .unit => .unit
  | .pair a b => .pair a.term b.term
  | .inl a => .inl a.term
  | .inr b => .inr b.term

/-- A bound variable at a type equal to its slot type. -/
def varDerivation {n : Nat} {Δ : BoundCtx (Ty α) n} (i : Fin n) {B : Ty α} (h : Δ.get i = B) :
    Derivation Φ Γ₀ Δ (.bv i) B :=
  h ▸ .bv

def Symbol.derivation {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} :
    (v : Symbol Δ A) → Derivation Φ Γ₀ Δ (v.term (Φ := Φ)) A
  | .var i _ h => varDerivation i h
  | .unit => .unit
  | .pair a b => .pair a.derivation b.derivation
  | .inl a => .inl a.derivation
  | .inr b => .inr b.derivation

/-- Evaluate a symbolic value in an environment. -/
def Symbol.eval {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}
    (ρ : Isotope.Semantics.BoundEnv (Val α) Δ) : Symbol Δ A → Val α A
  | .var i _ h => cast (congrArg (Val α) h) (ρ i)
  | .unit => PUnit.unit
  | .pair a b => (a.eval ρ, b.eval ρ)
  | .inl a => Sum.inl (a.eval ρ)
  | .inr b => Sum.inr (b.eval ρ)

/-- Give each slot of an atomic context its own index. -/
noncomputable def atomEnv {n : Nat} {Δ : BoundCtx (Ty α) n} (h : Atomic Δ) :
    Isotope.Semantics.BoundEnv (Val α) Δ :=
  fun i => cast (congrArg (Val α) (h i).choose_spec).symm (i.val : Nat)

/-- A symbolic value for every slot of `β`, over the context `Δ`. -/
abbrev Assignment {m n : Nat} (β : BoundCtx (Ty α) m) (Δ : BoundCtx (Ty α) n) :=
  (i : Fin m) → Symbol Δ (β.get i)

def Assignment.terms {m n : Nat} {β : BoundCtx (Ty α) m} {Δ : BoundCtx (Ty α) n}
    (ρ : Assignment β Δ) : Fin m → Tm Empty Φ n :=
  fun i => (ρ i).term

def Assignment.snoc {m n : Nat} {β : BoundCtx (Ty α) m} {Δ : BoundCtx (Ty α) n} {A : Ty α}
    (ρ : Assignment β Δ) (v : Symbol Δ A) : Assignment (β.snoc A) Δ :=
  Fin.cases v ρ

/-- Rename the variables of a symbolic value. -/
def Symbol.rename {n m : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) m}
    (ρ : BoundCtx.Renaming Δ Δ') {A : Ty α} : Symbol Δ A → Symbol Δ' A
  | .var i a h => .var (ρ.toFun i) a ((ρ.typed i).trans h)
  | .unit => .unit
  | .pair a b => .pair (a.rename ρ) (b.rename ρ)
  | .inl a => .inl (a.rename ρ)
  | .inr b => .inr (b.rename ρ)

/-- The outer shape of a value: a sum chooses a branch, a product combines,
unit has one shape with no atoms, empty has none, and an atom is one slot. -/
inductive Shape : Ty α → Type where
  | atom (a : α) : Shape (.base a)
  | unit : Shape .unit
  | pair {A B : Ty α} : Shape A → Shape B → Shape (.product A B)
  | inl {A B : Ty α} : Shape A → Shape (.coprod A B)
  | inr {A B : Ty α} : Shape B → Shape (.coprod A B)

/-- Append the fresh atom slots of a shape to a context. For a pair, the right
component's atoms come first and the left component's atoms are newest. -/
def Shape.extend {R : Ty α} : Shape R → {n : Nat} → BoundCtx (Ty α) n →
    (m : Nat) × BoundCtx (Ty α) m
  | .atom a, _, Δ => ⟨_, Δ.snoc (.base a)⟩
  | .unit, _, Δ => ⟨_, Δ⟩
  | .pair s₁ s₂, _, Δ => s₁.extend (s₂.extend Δ).2
  | .inl s, _, Δ => s.extend Δ
  | .inr s, _, Δ => s.extend Δ

/-- The older slots inside the extension. -/
def Shape.weaken {R : Ty α} : (s : Shape R) → {n : Nat} → (Δ : BoundCtx (Ty α) n) →
    BoundCtx.Renaming Δ (s.extend Δ).2
  | .atom a, _, Δ => .succ Δ (.base a)
  | .unit, _, Δ => .id Δ
  | .pair s₁ s₂, _, Δ => (s₂.weaken Δ).comp (s₁.weaken _)
  | .inl s, _, Δ => s.weaken Δ
  | .inr s, _, Δ => s.weaken Δ

/-- Extend a renaming over the fresh slots of a shape. -/
def Shape.extendRen {R : Ty α} : (s : Shape R) → {n m : Nat} → {Δ : BoundCtx (Ty α) n} →
    {Δ' : BoundCtx (Ty α) m} → BoundCtx.Renaming Δ Δ' →
    BoundCtx.Renaming (s.extend Δ).2 (s.extend Δ').2
  | .atom a, _, _, _, _, ρ => ρ.up _
  | .unit, _, _, _, _, ρ => ρ
  | .pair s₁ s₂, _, _, _, _, ρ => s₁.extendRen (s₂.extendRen ρ)
  | .inl s, _, _, _, _, ρ => s.extendRen ρ
  | .inr s, _, _, _, _, ρ => s.extendRen ρ

/-- The value of a shape, read from its fresh slots. -/
def Shape.symbol {R : Ty α} : (s : Shape R) → {n : Nat} → (Δ : BoundCtx (Ty α) n) →
    Symbol (s.extend Δ).2 R
  | .atom a, n, Δ => (Symbol.var (0 : Fin (n + 1)) a rfl : Symbol (Δ.snoc (.base a)) (.base a))
  | .unit, _, _ => .unit
  | .pair s₁ s₂, _, Δ => .pair (s₁.symbol _) ((s₂.symbol Δ).rename (s₁.weaken _))
  | .inl s, _, Δ => .inl (s.symbol Δ)
  | .inr s, _, Δ => .inr (s.symbol Δ)

/-- Instantiate the newest slot with a shape's value over its fresh slots. -/
def Shape.open {R : Ty α} (s : Shape R) {n : Nat} (Δ : BoundCtx (Ty α) n)
    (t : Tm Empty Φ (n + 1)) : Tm Empty Φ (s.extend Δ).1 :=
  t.bsubst (Fin.cases (s.symbol Δ).term (fun i => .bv ((s.weaken Δ).toFun i)))

/-- A request normal form. Arguments and returns are symbolic. After a
request, each reply shape extends the context by its fresh atom slots, in
which the continuation is again a head. An empty reply has no shape, so the
head records the call and its typed body only. -/
inductive Head : {n : Nat} → BoundCtx (Ty α) n → Ty α → Tm Empty Φ n → Type where
  | ret {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} (v : Symbol Δ A) : Head Δ A v.term
  | request {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}
      (f : Φ) (argument : Symbol Δ (instrSrc (τ := Ty α) f))
      {body : Tm Empty Φ (n + 1)}
      (typed : Derivation Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) f)) body A)
      (next : (s : Shape (instrTrg (τ := Ty α) f)) → Tm Empty Φ (s.extend Δ).1)
      (heads : ∀ s, Head (s.extend Δ).2 A (next s))
      (replay : ∀ s, AbortEquiv false Γ₀ (s.extend Δ).2 (s.open Δ body) (next s) A) :
      Head Δ A (.let₁ (.op f argument.term) body)

def Head.typing {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} {t : Tm Empty Φ n} :
    Head Δ A t → Derivation Φ Γ₀ Δ t A
  | .ret v => v.derivation
  | .request _ arg typed _ _ _ => .let₁ (.op arg.derivation) typed

/-- Repaired replay to a head. -/
def Normalizes {n : Nat} (Δ : BoundCtx (Ty α) n) (A : Ty α) (t : Tm Empty Φ n) : Prop :=
  ∃ u : Tm Empty Φ n, ∃ _ : Head Δ A u, AbortEquiv false Γ₀ Δ t u A

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
