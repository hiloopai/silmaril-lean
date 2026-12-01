module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Pure.Defs

/-! # Declared-pure primitives with atom results

The purity test `pe` declares some primitives pure. Here every declared-pure
primitive returns an atom (`PureAtomic pe`); arguments may have any type.

Atoms of the separating model are codes in a free algebra. An input atom is
`Code.input i`. A declared-pure call is answered at once with the code
`Code.app f x`, built from the operator and the encoded argument. It is not a
request: it is neither pending nor logged. Every other call is a pending
request that may complete with any reply, as in `pendingModel`.

Symbolic values `Free` mirror the codes. They are constructor trees whose atom
leaves are input variables or application nodes `app f x` of declared-pure
primitives over normalized arguments.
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

/-- Read a code as a value of an atom type. -/
def atomValue : (A : Ty α) → Code Φ → Option (CVal α Φ A)
  | .base _, c => some c
  | _, _ => none

/-- A pending request that may complete with any reply. -/
def pending (f : Φ) (x : CVal α Φ (instrSrc (τ := Ty α) f)) :
    CObs α Φ (CVal α Φ (instrTrg (τ := Ty α) f)) :=
  Tagged.ofOutcomes
    (insert (.error ⟨f, x⟩, 1) (Set.range fun y => (.ok y, FreeMonoid.of ⟨f, x, y⟩)))

open Classical in
/-- Declared-pure calls with atom results return their application code;
every other call is a pending request. -/
noncomputable def codeModel (pe : ε) :
    Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ) where
  eval f x :=
    if IsPure pe f then
      match atomValue (instrTrg (τ := Ty α) f) (Code.app f (encode x)) with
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
  | app (f : Φ) (hf : IsPure pe f) (a : α) (h : instrTrg (τ := Ty α) f = .base a)
      (x : Free Φ pe Δ (instrSrc (τ := Ty α) f)) : Free Φ pe Δ (.base a)

variable {pe : ε}

def Free.term {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} : Free Φ pe Δ A → Tm Empty Φ n
  | .var i _ _ => .bv i
  | .unit => .unit
  | .pair a b => .pair a.term b.term
  | .inl a => .inl a.term
  | .inr b => .inr b.term
  | .app f _ _ _ x => .op f x.term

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
  | .app _ _ _ h x => opDerivation h x.derivation

/-- Evaluate a symbolic value in an environment of the code model. -/
def Free.eval {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}
    (ρ : Isotope.Semantics.BoundEnv (CVal α Φ) Δ) : Free Φ pe Δ A → CVal α Φ A
  | .var i _ h => cast (congrArg (CVal α Φ) h) (ρ i)
  | .unit => PUnit.unit
  | .pair a b => (a.eval ρ, b.eval ρ)
  | .inl a => Sum.inl (a.eval ρ)
  | .inr b => Sum.inr (b.eval ρ)
  | .app f _ _ _ x => Code.app f (encode (x.eval ρ))

section Eliminators

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

/-- A declared-pure call as a symbolic value at its result type. -/
noncomputable def Free.call (f : Φ) (hf : IsPure pe f)
    (atom : ∃ a : α, instrTrg (τ := Ty α) f = .base a)
    (x : Free Φ pe Δ (instrSrc (τ := Ty α) f)) : Free Φ pe Δ (instrTrg (τ := Ty α) f) :=
  atom.choose_spec.symm ▸ Free.app f hf atom.choose atom.choose_spec x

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
