module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Forward.Example

/-! # Regression: a visible reply routed through a silent row

**Checked by evaluation:**
- in `fwdG`, row `1` is silent and rows `0` and `2` are visible;
- row `1` does not jump to itself;
- after elimination, nothing jumps to row `1`;
- the kept rows `0, 2` and the entry are `fwdSmall`'s, reindexed (`rfl`);
- every visible block, before and after elimination, is a one-request
  block. Row `0` keeps its request `query(inl ())`, operand included, and
  then routes the reply inline.

**Derived** (`fwdG_small'`, LetIter `Equiv`, with no observation premise).
`fwdG` and `fwdSmall` are equivalent, so the silent row reached mid-loop is
eliminated. The `inl` reply still reaches the next request with operand
`inr ()`, and the `inr` reply still leaves through exit `1` of two ordered
exits.

**Consequences.**
- `fwdG_valid`: repaired validity against `fwdSmall`.
- `fwdG_obs`: equal typed observations under every total choice. Those
  observations record each request's operand.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ForwardExample

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)
local notation "RT" => Tree (Event QOp (RAtom Unit QOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit QOp))

theorem fwdG_silent' : ¬ Silent fwdG 0 ∧ Silent fwdG 1 ∧ ¬ Silent fwdG 2 := fwdG_silent
theorem fwdG_noSelf' : (1 : Fin 3) ∉ targets (fwdG.block 1) := fwdG_noSelf
theorem fwdG_dead' : (1 : Fin 3) ∉ targets (fwdG.inlineRowAll 1).entry ∧
    ∀ k, (1 : Fin 3) ∉ targets ((fwdG.inlineRowAll 1).block k) := fwdG_dead

/-- The visible blocks are one-request before and after elimination. -/
theorem fwdG_oneRequest : oneRequestBlock (fwdG.block 0) = true ∧ oneRequestBlock (fwdG.block 2) = true ∧
    oneRequestBlock (fwdSmall.block 0) = true ∧ oneRequestBlock (fwdSmall.block 1) = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The silent row is eliminated.** -/
theorem fwdG_small' :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm fwdG fwdR)
      (graphTm fwdSmall smallR) PE :=
  fwdG_small

/-- **Validity, by derivation.** -/
theorem fwdG_valid :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase fwdW.typed) (FiniteCFG.HasType.erase smallW.typed) :=
  (fwdW.regionValidity_iff_iterAbortEquiv (false : Bool) smallW _ _).mpr (.equiv fwdG_small)

/-- **Equal observations under every total choice**, by soundness. -/
theorem fwdG_obs (ch : Choice Unit QOp) (htot : ChoiceTotal false ch) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        fwdG.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        fwdSmall.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  fwdW.region_obs_eq_of_regionValidity htot smallW _ _ fwdG_valid env₀

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ForwardExample
