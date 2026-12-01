module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Defs

/-! # Declared-pure primitives with atom and product results

The purity test `pe` declares some primitives pure. `PureAtomic pe` asks every
declared-pure primitive to return an atom. `PureProduct pe` allows any result
type generated from atoms, unit and products (`ProdTy`). Arguments may have
any type.

Atoms of the separating model are codes in a free algebra. An input atom is
`Code.input i`. A declared-pure call with a product-generated result is
answered at once, deterministically, with the value whose atom at the typed
path `p` is `Code.app f (pathTag p x)`, where `x` encodes the argument. An
atom result is `Code.app f x`. Such a call is not a request: it is neither
pending nor logged. Every other call is a pending request that may complete
with any reply, as in `pendingModel`.

Symbolic values `Free` mirror the codes. They are constructor trees whose atom
leaves are input variables or application nodes `app f hf prod a p x` of
declared-pure primitives over normalized arguments. The path `p` selects an
atom of the result; for an atom result it is `here`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom

open LocallyNameless (Derivation Tm)
open Reply (Γ₀)
open Silmaril.Semantics.NondeterministicTrace (Tagged)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Every declared-pure primitive returns an atom. -/
def PureAtomic (pe : ε) : Prop :=
  ∀ f : Φ, IsPure pe f → ∃ a : α, instrTrg (τ := Ty α) f = .base a

/-- Types generated from atoms, unit and products. -/
def ProdTy : Ty α → Prop
  | .base _ => True
  | .unit => True
  | .product A B => ProdTy A ∧ ProdTy B
  | .coprod _ _ => False
  | .empty => False

theorem prodTy_base (a : α) : ProdTy (.base a) := True.intro

theorem prodTy_unit : ProdTy (.unit : Ty α) := True.intro

/-- Every declared-pure primitive returns a type generated from atoms, unit and
products. -/
def PureProduct (pe : ε) : Prop :=
  ∀ f : Φ, IsPure pe f → ProdTy (instrTrg (τ := Ty α) f)

/-- A typed projection path from a type to one of its atoms. -/
inductive LeafPath : Ty α → α → Type where
  | here (a : α) : LeafPath (.base a) a
  | fst {A B : Ty α} {a : α} : LeafPath A a → LeafPath (.product A B) a
  | snd {A B : Ty α} {a : α} : LeafPath B a → LeafPath (.product A B) a

/-- Atom codes: input atoms and declared-pure applications to encoded values. -/
inductive Code (Φ : Type) where
  | input (k : Nat)
  | unit
  | pair (a b : Code Φ)
  | inl (a : Code Φ)
  | inr (b : Code Φ)
  | app (f : Φ) (x : Code Φ)
  deriving DecidableEq

/-- Values of the code model: atoms are codes. -/
abbrev CVal (α Φ : Type) := Ty.denote (fun _ : α => Code Φ)

/-- Encode a value of any type as a code. -/
def encode : {A : Ty α} → CVal α Φ A → Code Φ
  | .base _, c => c
  | .product _ _, (a, b) => .pair (encode a) (encode b)
  | .unit, _ => .unit
  | .coprod _ _, .inl a => .inl (encode a)
  | .coprod _ _, .inr b => .inr (encode b)
  | .empty, z => nomatch z

/-- A request of the code model. -/
structure CCall (α Φ : Type) [HasTy Φ (Ty α)] where
  generator : Φ
  argument : CVal α Φ (instrSrc (τ := Ty α) generator)

/-- A completed exchange of the code model. -/
structure CEvent (α Φ : Type) [HasTy Φ (Ty α)] where
  generator : Φ
  argument : CVal α Φ (instrSrc (τ := Ty α) generator)
  reply : CVal α Φ (instrTrg (τ := Ty α) generator)

/-- Ordered completed exchanges, each run possibly ending at a pending request. -/
abbrev CObs (α Φ : Type) [HasTy Φ (Ty α)] := Tagged (FreeMonoid (CEvent α Φ)) (CCall α Φ)

/-- Tag a code with a projection path. -/
def pathTag {T : Ty α} {a : α} : LeafPath T a → Code Φ → Code Φ
  | .here _, c => c
  | .fst p, c => .inl (pathTag p c)
  | .snd p, c => .inr (pathTag p c)

/-- Build a value of a type generated from atoms, unit and products from its
atom leaves; other types have no such value. -/
def pureValue : (T : Ty α) → ((a : α) → LeafPath T a → Code Φ) → Option (CVal α Φ T)
  | .base a, leaf => some (leaf a (.here a))
  | .unit, _ => some PUnit.unit
  | .product A B, leaf =>
    (pureValue A (fun a p => leaf a (.fst p))).bind fun x =>
      (pureValue B (fun a p => leaf a (.snd p))).map fun y => (x, y)
  | .coprod _ _, _ => none
  | .empty, _ => none

/-- A pending request that may complete with any reply. -/
def pending (f : Φ) (x : CVal α Φ (instrSrc (τ := Ty α) f)) :
    CObs α Φ (CVal α Φ (instrTrg (τ := Ty α) f)) :=
  Tagged.ofOutcomes
    (insert (.error ⟨f, x⟩, 1) (Set.range fun y => (.ok y, FreeMonoid.of ⟨f, x, y⟩)))

open Classical in
/-- A declared-pure call whose result type is generated from atoms, unit and
products returns, deterministically, the value whose atom at path `p` is the
code `Code.app f (pathTag p x)`. An atom result is `Code.app f x`. Every other
call is a pending request. -/
noncomputable def codeModel (pe : ε) :
    Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ) where
  eval f x :=
    if IsPure pe f then
      match pureValue (instrTrg (τ := Ty α) f) (fun _ p => Code.app f (pathTag p (encode x))) with
      | some v => pure v
      | none => pending f x
    else pending f x

/-- Run an exact derivation in the code model. -/
noncomputable def crun (pe : ε) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {A : Ty α}
    (d : Derivation Φ Γ₀ β t A) (ρ : Isotope.Semantics.BoundEnv (CVal α Φ) β) :
    CObs α Φ (CVal α Φ A) :=
  d.denote (CVal α Φ) (codeModel pe) (fun x => x.elim) ρ

/-- Symbolic values with declared-pure application nodes. -/
inductive Free (Φ : Type) [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε) {n : Nat}
    (Δ : BoundCtx (Ty α) n) : Ty α → Type where
  | var (i : Fin n) (a : α) (h : Δ.get i = .base a) : Free Φ pe Δ (.base a)
  | unit : Free Φ pe Δ .unit
  | pair {A B : Ty α} : Free Φ pe Δ A → Free Φ pe Δ B → Free Φ pe Δ (.product A B)
  | inl {A B : Ty α} : Free Φ pe Δ A → Free Φ pe Δ (.coprod A B)
  | inr {A B : Ty α} : Free Φ pe Δ B → Free Φ pe Δ (.coprod A B)
  | app (f : Φ) (hf : IsPure pe f) (prod : ProdTy (instrTrg (τ := Ty α) f)) (a : α)
      (p : LeafPath (instrTrg (τ := Ty α) f) a)
      (x : Free Φ pe Δ (instrSrc (τ := Ty α) f)) : Free Φ pe Δ (.base a)

variable {pe : ε}

/-- Project a term along a path, one `let₂` per product. -/
def projTerm {n : Nat} {T : Ty α} {a : α} : LeafPath T a → Tm Empty Φ n → Tm Empty Φ n
  | .here _, t => t
  | .fst p, t => projTerm p (.let₂ t (.bv 1))
  | .snd p, t => projTerm p (.let₂ t (.bv 0))

def projDerivation {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Φ n} :
    {T : Ty α} → {a : α} → (p : LeafPath T a) → Derivation Φ Γ₀ Δ t T →
      Derivation Φ Γ₀ Δ (projTerm p t) (.base a)
  | _, _, .here _, d => d
  | .product A B, _, .fst p, d =>
    projDerivation p (.let₂ d (varDerivation (Δ := (Δ.snoc A).snoc B) 1 rfl))
  | .product A B, _, .snd p, d =>
    projDerivation p (.let₂ d (varDerivation (Δ := (Δ.snoc A).snoc B) 0 rfl))

def Free.term {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} : Free Φ pe Δ A → Tm Empty Φ n
  | .var i _ _ => .bv i
  | .unit => .unit
  | .pair a b => .pair a.term b.term
  | .inl a => .inl a.term
  | .inr b => .inr b.term
  | .app f _ _ _ p x => projTerm p (.op f x.term)

/-- A call at a type equal to its result type. -/
def opDerivation {n : Nat} {Δ : BoundCtx (Ty α) n} {f : Φ} {a : Tm Empty Φ n} {B : Ty α}
    (h : instrTrg (τ := Ty α) f = B) (d : Derivation Φ Γ₀ Δ a (instrSrc (τ := Ty α) f)) :
    Derivation Φ Γ₀ Δ (.op f a) B :=
  h ▸ .op d

def Free.derivation {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} :
    (v : Free Φ pe Δ A) → Derivation Φ Γ₀ Δ v.term A
  | .var i _ h => varDerivation i h
  | .unit => .unit
  | .pair a b => .pair a.derivation b.derivation
  | .inl a => .inl a.derivation
  | .inr b => .inr b.derivation
  | .app _ _ _ _ p x => projDerivation p (.op x.derivation)

/-- Evaluate a symbolic value in an environment of the code model. -/
def Free.eval {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}
    (ρ : Isotope.Semantics.BoundEnv (CVal α Φ) Δ) : Free Φ pe Δ A → CVal α Φ A
  | .var i _ h => cast (congrArg (CVal α Φ) h) (ρ i)
  | .unit => PUnit.unit
  | .pair a b => (a.eval ρ, b.eval ρ)
  | .inl a => Sum.inl (a.eval ρ)
  | .inr b => Sum.inr (b.eval ρ)
  | .app f _ _ _ p x => Code.app f (pathTag p (encode (x.eval ρ)))

section Eliminators

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- Assemble a symbolic value of a type generated from atoms, unit and
products from symbolic values at its atom leaves. -/
def Free.build : (T : Ty α) → ProdTy T → ((a : α) → LeafPath T a → Free Φ pe Δ (.base a)) →
    Free Φ pe Δ T
  | .base a, _, leaf => leaf a (.here a)
  | .unit, _, _ => .unit
  | .product A B, h, leaf =>
    .pair (Free.build A h.1 (fun a p => leaf a (.fst p)))
      (Free.build B h.2 (fun a p => leaf a (.snd p)))
  | .coprod _ _, h, _ => h.elim
  | .empty, h, _ => h.elim

/-- A declared-pure call as a symbolic value at its result type: one
application node per atom leaf, unit components carry no node. -/
def Free.call (f : Φ) (hf : IsPure pe f) (prod : ProdTy (instrTrg (τ := Ty α) f))
    (x : Free Φ pe Δ (instrSrc (τ := Ty α) f)) : Free Φ pe Δ (instrTrg (τ := Ty α) f) :=
  Free.build _ prod (fun a p => .app f hf prod a p x)

def Free.unpair {A B : Ty α} : Free Φ pe Δ (.product A B) → Free Φ pe Δ A × Free Φ pe Δ B
  | .pair a b => (a, b)

def Free.caseOn {A B : Ty α} {C : Sort _} :
    Free Φ pe Δ (.coprod A B) → (Free Φ pe Δ A → C) → (Free Φ pe Δ B → C) → C
  | .inl a, kl, _ => kl a
  | .inr b, _, kr => kr b

def Free.emptyElim {C : Sort _} (v : Free Φ pe Δ .empty) : C := nomatch v

end Eliminators

/-- Give each slot of an atomic context its own input code. -/
noncomputable def codeEnv {n : Nat} {Δ : BoundCtx (Ty α) n} (h : Atomic Δ) :
    Isotope.Semantics.BoundEnv (CVal α Φ) Δ :=
  fun i => cast (congrArg (CVal α Φ) (h i).choose_spec).symm (Code.input i.val : Code Φ)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom
