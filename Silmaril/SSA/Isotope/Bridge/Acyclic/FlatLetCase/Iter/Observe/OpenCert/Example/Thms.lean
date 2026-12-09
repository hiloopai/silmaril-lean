module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenCert.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenCert.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenCert.Example

/-! # Regression: an inlined tail reading a capture, with jumps

**By evaluation.**
- In `capG`'s inlined row, the second segment reads the capture `b` as
  `bv 6`, below the first segment's binders, the tail's parameter and its
  own binders (`capG_row0'`). It jumps to row `1` or back to row `0`.
- That row is not a one-request block.
- `capC.pending = 1` and `capSplitC.pending = 0`. Specialization at any
  valuation keeps depth `1` (`capC_spec_pending`).

**Derived, at every valuation** (`capStep_equiv'`). The specialized
certificate's one progress step is exactly the specialized hand-split graph,
so the two compiled graphs are natively (LetIter `Equiv`) equivalent.

**Validity and observations.**
- `capG_split_valid'`: `capG`'s compiled region is repaired-valid against
  `capSplit`'s, by #7965's `regionValidity_of_valuations`. No observation
  is used.
- `capG_split_obs`: hence, under every total choice and every valuation of
  `b`, the original flat runs of the two graphs have equal typed weak
  observations (soundness).
- `capG_split_iff`: the general open converse, instantiated.

The capture is a read-only SSA value, not a writable register.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CapExample

open RunExample (PollOp)
open InlineExample (exitTy)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "RT" => Tree (Event PollOp (RAtom Unit PollOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit PollOp))
local notation "PE" => packedExitType (List.ofFn exitTy)

/-- `poll` is a visible request. -/
theorem poll_visible : ∀ f : PollOp, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

theorem capG_row0' : capG.block 0 =
    .let₁ (.op .poll .unit) (.case (.bv 0)
      (.let₁ .unit (.let₁ (.op .poll .unit) (.case (.bv 0) (.case (.bv 6) (.br 1 .unit) (.br 0 .unit)) (.br 2 .unit))))
      (.br 2 .unit)) :=
  capG_row0

theorem capG_not_oneRequest : oneRequestBlock (capG.block 0) = false := rfl

theorem capC_pending : capC.pending = 1 := rfl
theorem capSplitC_pending : capSplitC.pending = 0 := rfl

theorem capC_spec_pending (ρ : BoundEnv (CVal Unit PollOp) capβ) : (capC.spec capβ_enum ρ).pending = 1 :=
  OCertGraph.pending_spec' capC capβ_enum ρ

theorem capStep_equiv' (ρ : BoundEnv (CVal Unit PollOp) capβ) :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (graphTm (capG.bsubst (valσ capβ ρ)) capR) (graphTm (capSplit.bsubst (valσ capβ ρ)) splitR) PE :=
  capStep_equiv ρ

/-- **`capG` is valid against its hand-split form.** -/
theorem capG_split_valid' :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase capW.typed)
      (FiniteCFG.HasType.erase capSplitW.typed) :=
  capG_split_valid

/-- **Equal observations at every choice and valuation.** -/
theorem capG_split_obs (ch) (htot : ChoiceTotal false ch) (ρ : BoundEnv (CVal Unit PollOp) capβ) :
    obs PE ((region (choicePrimitive false ch) (encEnv ρ) capG.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) =
      obs PE ((region (choicePrimitive false ch) (encEnv ρ) capSplit.erase >>= fun out =>
        pure (packedExitValue out.1 out.2) : RT)) :=
  capW.region_obs_eq_of_regionValidity htot capSplitW _ _ capG_split_valid ρ

/-- **The open converse, instantiated.** -/
theorem capG_split_iff :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase capW.typed)
        (FiniteCFG.HasType.erase capSplitW.typed) ↔
      ∀ ch, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit PollOp) capβ,
        obs PE ((region (choicePrimitive false ch) (encEnv ρ) capG.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) =
          obs PE ((region (choicePrimitive false ch) (encEnv ρ) capSplit.erase >>= fun out =>
            pure (packedExitValue out.1 out.2) : RT)) :=
  ocertified_regionValidity_iff_obs poll_visible capβ_enum capC capSplitC _ _

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CapExample
