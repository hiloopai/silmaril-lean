module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Graph.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Graph.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Run.Example.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Example.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Graph.Example

/-! # Regression: two repeating original flat graphs, equated from step observations

`RunExample.pollG` polls the captured `x` and jumps back with `x`.
`parityG` polls `x` and jumps back with a flipped parity bit. Both exit with
the `inr` reply.

- `pollG_parityG_regionValidity`: their original `.cfg` regions are valid in
  the repaired class (`RepairedRegionValidity`, native region validity of
  #7686). This uses `Witness.regionValidity_of_obsQuotient`:
  - common dispatcher: `pollG`'s compiled body;
  - state maps: the identity for `pollG` and `parityQ` (forget the parity)
    for `parityG`;
  - premises: discharged by computing single-step and start-state runs in
    the choice models, and by `rfl` for the compiled bodies.
- `parityG_region_pending`: by #7708 soundness, the original flat run of
  `parityG` has, for every `k`, the history of `k` replies `inl ()` followed
  by a pending `poll ()`, exactly as `pollG` does (`RunExample.poll_pending`).
  The graph repeats without bound.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SimulateExample

open RunExample (PollOp pollG pollW evInl)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitValue)
open LetCase.Structural.Finite.Stop.PureAtom (Choice CCall CVal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive obs encEnv)

theorem pollG_parityG_regionValidity :
    RepairedRegionValidity (false : Bool) pollW.typed.erase parityW.typed.erase :=
  pollG_parityG_regionValidity_proof

theorem parityG_region_pending (ch : Choice Unit PollOp)
    (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) (BoundCtx.nil.snoc Ty.unit)) (k : Nat) :
    (Except.error (⟨.poll, ()⟩ : CCall Unit PollOp), (FreeMonoid.of evInl) ^ k) ∈
      obs (.coprod .unit .empty) ((region (choicePrimitive false ch) (encEnv ρ) parityG.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) :
          Silmaril.Elgot.ITree.Tree (Event PollOp (RAtom Unit PollOp)) (Silmaril.Isotope.Value (RAtom Unit PollOp)))) := by
  have e₁ : obs (.coprod .unit .empty) ((region (choicePrimitive false ch) (encEnv ρ) pollG.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) :
          Silmaril.Elgot.ITree.Tree (Event PollOp (RAtom Unit PollOp)) (Silmaril.Isotope.Value (RAtom Unit PollOp)))) =
      obs (.coprod .unit .empty) ((region (choicePrimitive false ch) (encEnv ρ) parityG.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) :
          Silmaril.Elgot.ITree.Tree (Event PollOp (RAtom Unit PollOp)) (Silmaril.Isotope.Value (RAtom Unit PollOp)))) :=
    Witness.region_obs_eq_of_regionValidity (RunExample.choiceTotal_false ch) pollW parityW _ _
      pollG_parityG_regionValidity ρ
  have e₂ : obs (.coprod .unit .empty) (runTm (choicePrimitive false ch) (encEnv ρ) (graphTm pollG RunExample.rowU)) =
      obs (.coprod .unit .empty) ((region (choicePrimitive false ch) (encEnv ρ) pollG.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) :
          Silmaril.Elgot.ITree.Tree (Event PollOp (RAtom Unit PollOp)) (Silmaril.Isotope.Value (RAtom Unit PollOp)))) :=
    obs_runTm_graphTm _ _ _ pollG RunExample.rowU _
  rw [← e₁, ← e₂]
  exact RunExample.poll_pending ch _ rfl k

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SimulateExample
