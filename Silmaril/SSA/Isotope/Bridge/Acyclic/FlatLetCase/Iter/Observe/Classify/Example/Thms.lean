module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Example

/-! # Regression: a transient row, a two-row silent cycle, and an escape

**Classified by evaluation.**
- The silent rows of `cycG` are in forwarding form (`cyc_fwd'`).
- The solver computes `diverges = [false, true, true, true, false]`. The
  transient row `1` and the cycle `2 ↔ 3` diverge; the escaping row `4`
  terminates.

**Normalized by derivation** (LetIter `Equiv`, with no observation premise).
1. `classify_equiv'` (#8146): the diverging rows collapse to the spin row
   `2`. The visible row's jump to `1` becomes `let _ := (); br 2 ()`, and
   its jump to `4` is unchanged.
2. #8140's `inlineRowAll_equiv'` inlines the terminating row `4`, which does
   not jump to itself.
3. `embed_equiv'` drops the dead rows `1`, `3` and `4`.

**Result** (`cyc_classified'`). `cycG` is `cycFinal`: `query(inr ())`, with
its operand kept, then the canonical spin on `inl`, or exit `1` (of two)
on `inr`. Validity and equal observations under every total choice follow.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ClassifyExample

open ForwardExample (QOp exitD)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)
local notation "RT" => Tree (Event QOp (RAtom Unit QOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit QOp))

theorem cyc_fwd' : SilentFwd cycG cycR cycSilent := cyc_fwd

theorem cyc_diverges' : (fun s => diverges cycG cycSilent s) = ![false, true, true, true, false] := cyc_diverges

/-- The collapse redirects the visible row's jump into the component only. -/
theorem cyc_visible :
    (cycG.collapseSelf (diverges cycG cycSilent) 2).block 0 =
      .let₁ (.op .query (.inr .unit)) (.case (.bv 0) (.let₁ .unit (.br 2 .unit)) (.br 4 .unit)) := rfl

theorem cyc_classified' :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm cycG cycR)
      (graphTm cycFinal finR) PE := cyc_classified

theorem cyc_valid :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase cycW.typed) (FiniteCFG.HasType.erase finW.typed) :=
  (cycW.regionValidity_iff_iterAbortEquiv (false : Bool) finW _ _).mpr (.equiv cyc_classified)

theorem cyc_obs (ch : Choice Unit QOp) (htot : ChoiceTotal false ch) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        cycG.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit QOp) BoundCtx.nil))
        cycFinal.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  cycW.region_obs_eq_of_regionValidity htot finW _ _ cyc_valid env₀

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.ClassifyExample
