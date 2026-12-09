module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Cert.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Cert.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Example.Thms

/-! # Regression: certified normalization with three segments

**Depths, by evaluation.**
- `threeC.pending = 2`: `threeRow` has three segments.
- `twoC.pending = 2`: each of `twoInl`'s rows has two segments.
- `oneC.pending = 0`.
- `threeG`'s only block is not a one-request block.

**One step** (`threeStep`). `threeC.step` reifies the first segment:
- its row `0` is one-request;
- its fresh row `1` carries the two remaining segments (depth `1`);
- `pending` drops to `1`, and the step is derivable.

**Normalization.** `threeC` is derivably equivalent to a certified graph with
nothing pending, all of whose blocks are one-request blocks.

**The converse, through the general theorem.**
- `threeG_one_iff`: the three-segment graph against the one-block polling graph.
- `twoInl_one_iff'`: #8082's `twoInl_one_iff`, now by the certified theorem.
- `threeG_twoInl_iff`: two multi-request graphs, against each other.

Each says repaired validity iff equal observations under every total choice.
The observations themselves are not computed.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CertExample

open RunExample (PollOp)
open InlineExample (exitTy pollSeg pollSegW)
open UninlineExample (twoInl twoInlW)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "RT" => Tree (Event PollOp (RAtom Unit PollOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit PollOp))
local notation "PE" => packedExitType (List.ofFn exitTy)

/-- `poll` is a visible request. -/
theorem poll_visible : ∀ f : PollOp, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

theorem threeC_pending : threeC.pending = 2 := rfl
theorem twoC_pending : twoC.pending = 2 := rfl
theorem oneC_pending : oneC.pending = 0 := rfl
theorem threeG_not_oneRequest : oneRequestBlock (threeG.block 0) = false := rfl

/-- The tail of `threeRow`: two segments. -/
abbrev threeTail : RowChain PollOp ![Un] exitTy Un := .cons Un pollSegW (.last pollSegW)

/-- The first progress step on `threeC`. -/
abbrev threeStep : CertGraph Unit PollOp exitTy := threeC.step pollSegW threeTail rfl

theorem threeStep_pending : threeStep.pending = 1 := by
  have h := CertGraph.pending_step' threeC pollSegW threeTail rfl
  rw [threeC_pending] at h
  exact Nat.succ_injective h

theorem threeStep_row0 : oneRequestBlock (threeStep.g.block 0) = true := rfl

theorem threeStep_fresh : (threeStep.chain (Fin.last 1)).mids = [pollSeg] :=
  CertGraph.stepChain_last' threeC pollSegW threeTail

theorem threeStep_equiv :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (graphTm threeG ![Un]) (graphTm threeStep.g threeStep.R) PE :=
  CertGraph.step_equiv' threeC pollSegW threeTail rfl

/-- **`threeC` normalizes.** -/
theorem threeC_normalize :
    ∃ C' : CertGraph Unit PollOp exitTy, C'.pending = 0 ∧ (∀ j, oneRequestBlock (C'.g.block j) = true) ∧
      LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
        (graphTm threeG ![Un]) (graphTm C'.g C'.R) PE :=
  CertGraph.normalize' threeC

/-- **The converse for the three-segment graph.** -/
theorem threeG_one_iff :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase threeW.typed)
        (FiniteCFG.HasType.erase (chainGraphW InlineExample.one (a := .unit) .unit).typed) ↔
      ∀ ch, ChoiceTotal false ch →
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            threeG.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            (chainGraph InlineExample.one .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  certified_regionValidity_iff_obs poll_visible threeC oneC _ _

/-- **#8082's two-inlined-row converse, by the certified theorem.** -/
theorem twoInl_one_iff' :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase twoInlW.typed)
        (FiniteCFG.HasType.erase (chainGraphW InlineExample.one (a := .unit) .unit).typed) ↔
      ∀ ch, ChoiceTotal false ch →
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            twoInl.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            (chainGraph InlineExample.one .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  certified_regionValidity_iff_obs poll_visible twoC oneC _ _

/-- **Two multi-request graphs, against each other.** -/
theorem threeG_twoInl_iff :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase threeW.typed)
        (FiniteCFG.HasType.erase twoInlW.typed) ↔
      ∀ ch, ChoiceTotal false ch →
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            threeG.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            twoInl.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  certified_regionValidity_iff_obs poll_visible threeC twoC _ _

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CertExample
