module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Defs
public import Silmaril.SSA.Isotope.LetCase.AbortSequence.Thms

/-! # Requests with possibly empty replies in native LetCase

The types have no atoms, and every primitive is effectful. Argument and reply
types are arbitrary, so a request may have an empty reply. Its continuation is
then unreachable, but the request itself is still performed.

The equations are the opt-in `AbortEquiv false`: the native theory with typed
empty sequencing. The separating model records every completed exchange in
order, as the existing ordered trace model does, and in addition reports each
request as a pending observation. A request with an empty reply is therefore
still observed.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open LetSeq.StraightLine.Structural (Log Event)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open scoped LetSeq.StraightLine.Structural

variable {Φ : Type} [HasTy Φ Types]

/-- A request: a generator and its argument value. -/
structure Call (Φ : Type) [HasTy Φ Types] where
  generator : Φ
  argument : Value (instrSrc (τ := Types) generator)

/-- Ordered completed exchanges, each run possibly ending at a pending request. -/
abbrev Obs (Φ : Type) [HasTy Φ Types] := Tagged (Log Empty Φ) (Call Φ)

/-- A request may stay pending, or complete with any reply of its type. -/
def pendingModel : Isotope.Semantics.InstructionModel Value Φ (Obs Φ) where
  eval f x := Tagged.ofOutcomes
    (insert (.error ⟨f, x⟩, 1) (Set.range fun y => (.ok y, FreeMonoid.of ⟨f, x, y⟩)))

/-- Run an exact derivation in the pending-request model. -/
def prun {n : Nat} {β : Context n} {t : Term Φ n} {A : Types}
    (d : Derivation Φ Γ₀ β t A) (ρ : Isotope.Semantics.BoundEnv Value β) : Obs Φ (Value A) :=
  d.denote Value pendingModel (fun x => x.elim) ρ

/-- Typing of a constructor term at any signature over atom-free types. -/
def _root_.Silmaril.Isotope.LetCase.Structural.Finite.Constructor.derivation {n : Nat} {β : Context n} {A : Types} :
    (v : Constructor A) → Derivation Φ Γ₀ β v.term A
  | .unit => .unit
  | .pair a b => .pair a.derivation b.derivation
  | .inl a => .inl a.derivation
  | .inr b => .inr b.derivation

/-- A closed request normal form. A request may have an empty reply type; then
there is no reply, and the head records the call and its typed body only. -/
inductive Head (A : Types) : Term Φ 0 → Type where
  | ret (v : Constructor A) : Head A v.term
  | request (f : Φ) (argument : Constructor (instrSrc f))
      {body : Term Φ 1} (typed : Derivation Φ Γ₀ (.snoc .nil (instrTrg f)) body A)
      (next : Constructor (instrTrg f) → Term Φ 0)
      (heads : ∀ x, Head A (next x))
      (replay : ∀ x, AbortEquiv false Γ₀ .nil (Tm.instantiate body x.term) (next x) A) :
      Head A (.let₁ (.op f argument.term) body)

def Head.typing {A : Types} {t : Term Φ 0} : Head A t → Derivation Φ Γ₀ .nil t A
  | .ret v => v.derivation
  | .request _ arg typed _ _ _ => .let₁ (.op arg.derivation) typed

/-- Repaired replay to a head. -/
def Normalizes (A : Types) (t : Term Φ 0) : Prop :=
  ∃ u : Term Φ 0, ∃ _ : Head A u, AbortEquiv false Γ₀ .nil t u A

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
