module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Example.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Uninline.Example

/-! # Regression: two inlined rows with cross jumps

**Checked by evaluation.**
- `twoInl_row0'`: row `0` of `twoInl` is `inlineAt (pollTo 1) pollSeg`.
- Neither row is a one-request block.
- In `reified`:
  - rows `0` and `2` are one-request blocks;
  - row `1` is the reindexed inlined row (`reified_row1'`), with one-request
    segments.

**Derivable.**
- `twoInl_step'`: the step, natively.
- `twoInl_reified_valid`: `twoInl` is valid against `reified`.

**The converse for the two-inlined-row graph** (`twoInl_one_iff`).
- `twoInl` is valid against the one-block polling graph iff their
  observations agree under every total choice.
- The proof: the step moves validity and observations to `reified`, which
  has one inlined row, at row `1`, and #8060's nonzero-row converse applies
  there.
- The observations themselves are not computed here.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.UninlineExample

open RunExample (PollOp)
open InlineExample (exitTy exit_nonempty pollSeg)
open InlineRowExample (pollTo oneRow rowTy)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "RT" => Tree (Event PollOp (RAtom Unit PollOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit PollOp))
local notation "PE" => packedExitType (List.ofFn exitTy)

theorem twoInl_row0' : twoInl.block 0 = Flat.inlineAt (pollTo 1) pollSeg := twoInl_row0
theorem twoInl_not_oneRequest' :
    oneRequestBlock (twoInl.block 0) = false ∧ oneRequestBlock (twoInl.block 1) = false := twoInl_not_oneRequest
theorem reified_row1' : reified.block 1 = row1'.code ∧ row1'.OneRequest := ⟨reified_row1, row1'_oneRequest⟩
theorem reified_rows' :
    oneRequestBlock (reified.block 0) = true ∧ oneRequestBlock (reified.block 2) = true ∧
      oneRequestBlock (reified.block 1) = false := reified_rows

theorem twoInl_step' :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (graphTm twoInl rowTy) (graphTm reified rowTy3) PE :=
  twoInl_step

/-- **`twoInl` is valid against its reification.** -/
theorem twoInl_reified_valid :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase twoInlW.typed)
      (FiniteCFG.HasType.erase reifiedW.typed) :=
  (twoInlW.regionValidity_iff_iterAbortEquiv _ reifiedW _ _).mpr (.equiv twoInl_step)

/-- **The converse for the two-inlined-row graph.** -/
theorem twoInl_one_iff :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase twoInlW.typed)
        (FiniteCFG.HasType.erase (chainGraphW InlineExample.one (a := .unit) .unit).typed) ↔
      ∀ ch, ChoiceTotal false ch →
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            twoInl.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            (chainGraph InlineExample.one .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) := by
  rw [validity_congr' twoInlW reifiedW (chainGraphW InlineExample.one (a := .unit) .unit) twoInl_step _
    (FiniteCFG.HasType.erase reifiedW.typed) _]
  rw [rowGraph_regionValidity_iff_obs_at QuotientExample.poll_visible exit_nonempty reifiedW 1 row1' reified_row1
    row1'_oneRequest ⟨.unit, trivial⟩ reified_others (fun _ => .unit) (i := 0) (a := .unit) reified_entry (by decide)
    .unit (fun _ => rfl) (chainGraphW InlineExample.one (a := .unit) .unit) 0 oneRow rfl
    InlineRowExample.oneRow_oneRequest trivial (fun k hk => absurd (Fin.fin_one_eq_zero k) hk)
    (fun k => by fin_cases k; exact .unit) (i' := 0) (a' := .unit) rfl (by decide) .unit (fun _ => rfl) _ _]
  exact forall_congr' fun ch => forall_congr' fun htot => by
    rw [obs_congr' twoInlW reifiedW twoInl_step htot]

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.UninlineExample
