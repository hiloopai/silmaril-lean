module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ReplyQuery.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Typed.Defs

/-! # Choice models as raw interaction-tree primitives

An admissible choice model `choiceModel pe ch` answers each declared-pure
call at once and leaves every other call pending with every reply. Its raw
counterpart, over the erased runtime values whose atoms carry codes
(`RAtom α Φ = Σ _ : α, Code Φ`), is the primitive `choicePrimitive pe ch`:
- a declared-pure call on the encoding of a typed argument returns the
  encoding of the same answer as the choice model (`pureAnswer`), with no
  event;
- every other call is the existing free request: one event recording the
  instruction and its argument, continuing with the reply.

The universe is `Type`: the erased atoms are in `Type`, and so are the
events, independently of the atom-carrier universe required by the typed
erasure comparison `FlatLetCase.denote_tree`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice

open LambdaSSA.Semantics.Interaction (Event Primitive request)
open Silmaril.Isotope.Semantics (encodeValue)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Erased atoms carrying codes. -/
abbrev RAtom (α Φ : Type) := Sigma (fun _ : α => Code Φ)

open Classical in
/-- The answer of the choice model to a declared-pure call: the code-model
value at a product-generated result, the choice otherwise. -/
noncomputable def pureAnswer (ch : Choice α Φ) (f : Φ) (a : CVal α Φ (instrSrc (τ := Ty α) f)) :
    Option (CVal α Φ (instrTrg (τ := Ty α) f)) :=
  if ProdTy (instrTrg (τ := Ty α) f) then
    pureValue (instrTrg (τ := Ty α) f) (fun _ p => Code.app f (pathTag p (encode a)))
  else ch f (encode a)

open Classical in
/-- The raw primitive of a choice model. -/
noncomputable def choicePrimitive (pe : ε) (ch : Choice α Φ) : Primitive (Event Φ (RAtom α Φ)) Φ (RAtom α Φ) :=
  fun f x =>
    if IsPure pe f then
      if h : ∃ a : CVal α Φ (instrSrc (τ := Ty α) f), encodeValue _ (instrSrc (τ := Ty α) f) a = x then
        match pureAnswer ch f h.choose with
        | some v => pure (encodeValue _ (instrTrg (τ := Ty α) f) v)
        | none => request f x
      else request f x
    else request f x

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice
