module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Example

/-! # Regression: a three-block polling chain against one block

`poll3_poll1_iff` applies `Witness.regionValidity_iff_obs_oneRequest` to two
original flat graphs of different sizes. Every hypothesis is discharged on
the actual graphs:
- closedness and the direct entry, by `rfl`;
- enumeration parameters (`unit`);
- the per-block one-request witnesses (`block3_step`, `block1_step`), by
  computing each block's compiled run in the choice models.

So native region validity of the two `.cfg` regions is equivalent to
equality of their typed weak observations. The regression does not compute
those observations.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.OneRequestExample

open RunExample (PollOp)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

theorem poll3_poll1_iff :
    RepairedRegionValidity (false : Bool) poll3W.typed.erase poll1W.typed.erase ↔ ∀ ch, ChoiceTotal false ch →
      obs (packedExitType (List.ofFn (fun _ : Fin 1 => (Ty.unit : Ty Unit))))
          ((region (choicePrimitive false ch) (encEnv (env₀ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            poll3G.erase >>= fun out => pure (packedExitValue out.1 out.2) :
              Silmaril.Elgot.ITree.Tree (Event PollOp (RAtom Unit PollOp)) (Silmaril.Isotope.Value (RAtom Unit PollOp)))) =
        obs (packedExitType (List.ofFn (fun _ : Fin 1 => (Ty.unit : Ty Unit))))
          ((region (choicePrimitive false ch) (encEnv (env₀ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            poll1G.erase >>= fun out => pure (packedExitValue out.1 out.2) :
              Silmaril.Elgot.ITree.Tree (Event PollOp (RAtom Unit PollOp)) (Silmaril.Isotope.Value (RAtom Unit PollOp)))) :=
  poll3_poll1_iff_proof

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.OneRequestExample
