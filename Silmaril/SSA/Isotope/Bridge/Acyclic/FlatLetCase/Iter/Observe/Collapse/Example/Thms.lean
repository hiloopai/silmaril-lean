module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse.Example

/-! # Regression: closed silent components after a visible request

**Checked by evaluation:**
- the silent rows of `oneG` (`{1}`) and of `twoG` (`{1, 2}`) form closed
  silent components: they are operation-free, jump only inside, and reach
  no exit;
- the collapsed visible rows are `query(inl ())` and `query(inr ())`, with
  the `inr` reply at exit `1` of two;
- the collapsed graphs' visible rows are one-request blocks, and `spin`
  only jumps to itself.

**Derived** (`collapse_equiv'`, LetIter `Equiv`, with no observation
premise):
- `oneG_small'`: the state-varying singleton self-loop is the canonical
  `spin`;
- `twoG_small'`: the two-row cycle is `spin`.

**Consequences.** Each graph is repaired-valid against its collapse, with
equal operand-recording observations under every total choice
(`oneG_obs`, `twoG_obs`).
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CollapseExample

open ForwardExample (QOp exitD)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)
local notation "RT" => Tree (Event QOp (RAtom Unit QOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit QOp))

theorem oneG_closed' : ClosedSilent oneG oneC := oneG_closed
theorem twoG_closed' : ClosedSilent twoG twoC := twoG_closed

theorem collapsed_shape : oneRequestBlock (oneSmall.block 0) = true ∧ oneRequestBlock (twoSmall.block 0) = true ∧
    oneSmall.block 1 = .br 1 .unit ∧ twoSmall.block 1 = .br 1 .unit := ⟨rfl, rfl, rfl, rfl⟩

theorem oneG_small' :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm oneG oneR)
      (graphTm oneSmall spinR) PE := oneG_small

theorem twoG_small' :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm twoG twoR)
      (graphTm twoSmall spinR) PE := twoG_small

theorem oneG_valid :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase oneW.typed)
      (FiniteCFG.HasType.erase oneSmallW.typed) :=
  (oneW.regionValidity_iff_iterAbortEquiv (false : Bool) oneSmallW _ _).mpr (.equiv oneG_small)

theorem twoG_valid :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase twoW.typed)
      (FiniteCFG.HasType.erase twoSmallW.typed) :=
  (twoW.regionValidity_iff_iterAbortEquiv (false : Bool) twoSmallW _ _).mpr (.equiv twoG_small)

theorem oneG_obs (ch : Choice Unit QOp) (htot : ChoiceTotal false ch) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        oneG.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        oneSmall.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  oneW.region_obs_eq_of_regionValidity htot oneSmallW _ _ oneG_valid env₀

theorem twoG_obs (ch : Choice Unit QOp) (htot : ChoiceTotal false ch) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        twoG.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        twoSmall.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  twoW.region_obs_eq_of_regionValidity htot twoSmallW _ _ twoG_valid env₀

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.CollapseExample
