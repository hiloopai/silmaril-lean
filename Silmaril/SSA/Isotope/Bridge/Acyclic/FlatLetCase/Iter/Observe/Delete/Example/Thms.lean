module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Example.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Expand.Example.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete.Example

/-! # Regressions: generic farthest-first deletion and classification

**A two-row terminating chain beside a spin** (`chainG`).
- The ranks are `2` for row `1` and `1` for row `2`, so the deletion order is
  `[1, 2]` (`chain_order'`). Row `3` diverges.
- `chain_block'`: the classified graph is exactly `chainCls`. Row `0`'s jump
  to `1` becomes `let _ := (); let _ := (); exit₁ ()`, with the second
  ordinal. Row `4`'s jump to `2` becomes `let _ := (); exit₁ ()`. Its jump
  to `3` becomes `let _ := (); br 3 ()`, the canonical spin. Both
  `query` operands are kept.
- `chain_code'`: the final codes of the terminating rows.
- `chain_classified'`, `chain_valid` and `chain_obs` hold with the generic
  witness `Witness.classified`. Observations are derived from validity; no
  observation premise is used.

**#8156's regression, generically** (`cyc_generic'`). On `cycG`,
`FiniteCFG.classified` deletes row `4` and collapses rows `1, 2, 3` to the
spin `2`. Dropping the dead rows gives #8156's `cycFinal`.

**Composed with #8152's state expansion** (`esc_generic'`). The
state-dependent silent row of `escG` is expanded and normalized (`escNorm`),
then classified generically. The `inl` state's row is deleted. The `inr`
state's row is the spin (`norm_block0'`): `query(inl ())`, then exit `1`
with `()` on `inl`, or the spin on `inr`. `esc_generic_valid` gives validity
against the generic witness.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open ForwardExample (QOp exitD)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)
local notation "RT" => Tree (Event QOp (RAtom Unit QOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit QOp))

namespace DeleteExample

theorem chain_fwd' : SilentFwd chainG chainR chainSilent := chain_fwd

theorem chain_order' : deletionOrder chainG chainSilent = [1, 2] := chain_order

theorem chain_ranks' : termRank chainG chainSilent 1 = 2 ∧ termRank chainG chainSilent 2 = 1 := chain_ranks

theorem chain_diverges' : (fun s => diverges chainG chainSilent s) = ![false, false, false, true, false] :=
  chain_diverges

theorem chain_entry' : (chainG.classified chainSilent 3).entry = chainCls.entry := chain_entry

theorem chain_block' (k : Fin 5) : (chainG.classified chainSilent 3).block k = chainCls.block k := chain_block k

theorem chain_code' : deletedCode chainG chainSilent 1 = some (.let₁ .unit (.br 6 .unit)) ∧
    deletedCode chainG chainSilent 2 = some (.br 6 .unit) := chain_code

theorem chain_classified' :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm chainG chainR)
      (graphTm (chainG.classified chainSilent 3) chainR) PE := chain_classified

/-- The classified graph's typing witness. -/
abbrev clsW : Witness (chainG.classified chainSilent 3) BoundCtx.nil chainR exitD :=
  chainW.classified chainSilent 3 rfl

theorem chain_valid :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase chainW.typed)
      (FiniteCFG.HasType.erase clsW.typed) :=
  classified_valid chainW chain_fwd (spin := 3) rfl

theorem chain_obs (ch : Choice Unit QOp) (htot : ChoiceTotal false ch) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        chainG.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        (chainG.classified chainSilent 3).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  chainW.region_obs_eq_of_regionValidity htot clsW _ _ chain_valid env₀

end DeleteExample

namespace ClassifyExample

theorem cyc_order' : deletionOrder cycG cycSilent = [4] := cyc_order

/-- #8156's normal form, by the generic classifier. -/
theorem cyc_generic' :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm cycG cycR)
      (graphTm cycFinal finR) PE := cyc_generic

end ClassifyExample

namespace ExpandExample

theorem norm_fwd' : SilentFwd escNorm expR normSilent := norm_fwd

theorem norm_order' : deletionOrder escNorm normSilent = [1] := norm_order

theorem norm_block0' : (escNorm.classified normSilent 2).block 0 =
    .let₁ (.op .query (.inl .unit))
      (.let₁ (.bv 0) (.case (.bv 0) (.let₁ (.bv 0) (.br 4 .unit)) (.let₁ (.bv 0) (.br 2 .unit)))) := norm_block0

/-- **State expansion (#8152), then the generic classifier.** -/
theorem esc_generic' :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm escG escR)
      (graphTm (escNorm.classified normSilent 2) expR) PE := esc_generic

theorem esc_generic_valid :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase escW.typed)
      (FiniteCFG.HasType.erase (normW.classified normSilent 2 rfl).typed) :=
  (escW.regionValidity_iff_iterAbortEquiv (false : Bool) (normW.classified normSilent 2 rfl) _ _).mpr
    (.equiv esc_generic)

end ExpandExample

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
