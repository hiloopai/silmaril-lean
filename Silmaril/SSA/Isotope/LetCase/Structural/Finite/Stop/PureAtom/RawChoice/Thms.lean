module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Defs
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice

/-! # Choice models as raw interaction-tree primitives

Primitive-level correctness of `choicePrimitive pe ch` against the typed
choice model `choiceModel pe ch`:
- `prim_pure` (total choice): a declared-pure call on an encoded typed
  argument returns, with no event, the encoding of the value that the
  choice model returns.
- `prim_effectful`: a call of any other instruction on an encoded typed
  argument is exactly one event recording the instruction and that
  argument, continuing with the reply itself, so every typed reply flows
  through; the choice model leaves the same call `pending`, with every
  reply. `prim_request` is the same on any raw argument.
- `vis_ne_of_event_ne`: visible steps with different events differ at
  their first observation.

Not provided here: the correspondence of whole runs (finite prefix
histories of erased trees against `CObs` outcomes), and any transport of
`ValidAt` across universes.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice

open LambdaSSA.Semantics.Interaction (Event request)
open Silmaril.Isotope.Semantics (encodeValue)
open Silmaril.Elgot.ITree (Tree)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {ch : Choice α Φ} {f : Φ}

/-- A total choice answers every declared-pure call. -/
theorem pureAnswer_isSome (htot : ChoiceTotal pe ch) (hf : IsPure pe f)
    (a : CVal α Φ (instrSrc (τ := Ty α) f)) : ∃ V, pureAnswer ch f a = some V :=
  RawChoice.pureAnswer_isSome_proof htot hf a

theorem eval_of_pureAnswer (hf : IsPure pe f) (a : CVal α Φ (instrSrc (τ := Ty α) f))
    {V : CVal α Φ (instrTrg (τ := Ty α) f)} (hV : pureAnswer ch f a = some V) :
    (choiceModel pe ch).eval f a = pure V :=
  RawChoice.eval_of_pureAnswer_proof hf a hV

theorem prim_of_pureAnswer (hf : IsPure pe f) (a : CVal α Φ (instrSrc (τ := Ty α) f))
    {V : CVal α Φ (instrTrg (τ := Ty α) f)} (hV : pureAnswer ch f a = some V) :
    choicePrimitive pe ch f (encodeValue _ _ a) = pure (encodeValue _ _ V) :=
  RawChoice.prim_of_pureAnswer_proof hf a hV

/-- **Declared-pure calls** return the choice model's answer, with no event. -/
theorem prim_pure (htot : ChoiceTotal pe ch) (hf : IsPure pe f) (a : CVal α Φ (instrSrc (τ := Ty α) f)) :
    ∃ V, (choiceModel pe ch).eval f a = pure V ∧
      choicePrimitive pe ch f (encodeValue _ _ a) = pure (encodeValue _ _ V) :=
  RawChoice.prim_pure_proof htot hf a

theorem prim_request (hf : ¬ IsPure pe f) (x : _root_.Silmaril.Isotope.Value (RAtom α Φ)) :
    choicePrimitive pe ch f x = request f x :=
  RawChoice.prim_request_proof hf x

/-- **Other calls** are one event with the instruction and argument, then the
reply; the choice model leaves them pending. -/
theorem prim_effectful (hf : ¬ IsPure pe f) (a : CVal α Φ (instrSrc (τ := Ty α) f)) :
    (choiceModel pe ch).eval f a = pending f a ∧
      choicePrimitive pe ch f (encodeValue _ _ a) =
        Silmaril.Elgot.ITree.vis (Event.call f (encodeValue _ _ a)) pure :=
  RawChoice.prim_effectful_proof hf a

theorem vis_ne_of_event_ne {A B : Type} {e₁ e₂ : Event Φ A (_root_.Silmaril.Isotope.Value A)}
    (k₁ k₂ : _root_.Silmaril.Isotope.Value A → Tree (Event Φ A) B) (h : e₁ ≠ e₂) :
    Silmaril.Elgot.ITree.vis e₁ k₁ ≠ Silmaril.Elgot.ITree.vis e₂ k₂ :=
  RawChoice.vis_ne_of_event_ne_proof k₁ k₂ h

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice
