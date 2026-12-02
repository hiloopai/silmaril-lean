module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Example

/-! # Raw choice primitive on erased terms

- `nest12_tree`, `nest21_tree`: the erased terms `k1(k2(x))` and `k2(k1(x))`
  run as two events, in evaluation order, each continuing with its reply.
- `swapped_ne`: the swapped emitted requests give different trees (their
  first events differ).
- `test_tree`, `test_no_event`: the declared-pure `s(x)` returns the
  encoded choice answer `inl ()` with no event; `test_model`: the typed
  choice model returns the same answer.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.RawExample

open EffectExample (EOp)
open LambdaSSA.Semantics.Interaction (Event term)
open Silmaril.Elgot.ITree (Tree vis)

theorem chE_total : ChoiceTotal (false : Bool) chE := chE_total_proof

theorem nest12_tree : term (choicePrimitive (false : Bool) chE) env nest12 =
    vis (Event.call EOp.k2 x) (fun y => vis (Event.call EOp.k1 y) pure) := nest12_tree_proof

theorem nest21_tree : term (choicePrimitive (false : Bool) chE) env nest21 =
    vis (Event.call EOp.k1 x) (fun y => vis (Event.call EOp.k2 y) pure) := nest21_tree_proof

theorem swapped_ne :
    term (choicePrimitive (false : Bool) chE) env nest12 ≠ term (choicePrimitive (false : Bool) chE) env nest21 :=
  swapped_ne_proof

theorem test_tree : term (choicePrimitive (false : Bool) chE) env test =
    pure (Silmaril.Isotope.Semantics.encodeValue _ (instrTrg (τ := Ty Unit) EOp.s) vs) := test_tree_proof

theorem test_no_event {R : Type} (e : Event EOp (RAtom Unit EOp) R)
    (k : R → Tree (Event EOp (RAtom Unit EOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit EOp))) :
    term (choicePrimitive (false : Bool) chE) env test ≠ vis e k := test_no_event_proof e k

theorem test_model : (choiceModel (false : Bool) chE).eval EOp.s (Code.input 0 : Code EOp) = pure vs :=
  test_model_proof

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.RawExample
