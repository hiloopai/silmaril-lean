module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand.Example

/-! # Regression: one state escapes, the other spins

`escG`'s silent row routes on its `unit + unit` state. State `inl` leaves
through exit `1` of two. State `inr` returns to the row in state `inr`
forever. Every step below is a LetIter `Equiv` derivation; no observation
is assumed.

1. `esc_expand'` (`expand_equiv'`): row `1` splits into a `unit` row per
   state. The visible request's reply is evaluated once, then dispatched.
2. `esc_norm'` (`graphTm_block_congr'`): each specialized block reduces to
   its exact destination, by `caseBetaL`/`caseBetaR` and `letBeta`. State
   `inl` becomes `exit₁ ()`; state `inr` becomes the self-loop `br 2 ()`.
3. `esc_final'` (#8140's `inlineRowAll_equiv'`, then `embed_equiv'`): the
   escaping row is eliminated.

Result (`esc_classified'`): `escG` is `escFinal`. The program queries
`inl ()`, then exits through exit `1` on an `inl` reply, or enters the
canonical spin on an `inr` reply. `escFinal_spin'` checks that the spin row
is a closed silent component. Repaired validity and equal observations
under every total choice follow (`esc_valid`, `esc_obs`).
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ExpandExample

open ForwardExample (QOp exitD)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)
local notation "RT" => Tree (Event QOp (RAtom Unit QOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit QOp))

theorem esc_expand' : LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
    (graphTm escG escR) (graphTm escExp expR) PE := esc_expand

theorem esc_norm' : LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
    (graphTm escExp expR) (graphTm escNorm expR) PE := esc_norm

theorem esc_final' : LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
    (graphTm escNorm expR) (graphTm escFinal finR) PE := esc_final

/-- **The state-dependent silent row, classified.** -/
theorem esc_classified' : LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
    (graphTm escG escR) (graphTm escFinal finR) PE := esc_classified

theorem escFinal_spin' : ClosedSilent escFinal ![false, true] := escFinal_spin

theorem esc_valid :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase escW.typed) (FiniteCFG.HasType.erase finW.typed) :=
  (escW.regionValidity_iff_iterAbortEquiv (false : Bool) finW _ _).mpr (.equiv esc_classified)

theorem esc_obs (ch : Choice Unit QOp) (htot : ChoiceTotal false ch) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        escG.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        escFinal.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  escW.region_obs_eq_of_regionValidity htot finW _ _ esc_valid env₀

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ExpandExample
