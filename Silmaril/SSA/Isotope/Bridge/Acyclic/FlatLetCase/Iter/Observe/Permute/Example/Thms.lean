module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Example.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Permute.Example

/-! # Regression: an inlined row at row `1`, reached by jumps

**Checked by evaluation.**
- `swapRow_entry'`: the entry jumps to row `1`.
- `swapRow_row0'`: row `0` is `pollTo 1`, which jumps to row `1` on `inl`.
- `swapRow_row1'`: row `1` is the relabeled inlined row; it is not a
  one-request block, but its segments are (`row1_oneRequest'`).

**The nonzero-row converse, instantiated** (`swapRow_one_iff`): against the
one-block polling graph, every hypothesis discharged on the actual graphs.

**Validity without new observations.**
- `swapRow_twoRow_valid`: `swapRow` is valid against `twoRow`, by the
  derivable row permutation alone.
- `swapRow_one_valid`: hence it is valid against one poll per iteration,
  composed with #8050's `twoRow_one_valid`.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.PermuteExample

open RunExample (PollOp)
open InlineExample (exitTy exit_nonempty)
open InlineRowExample (pollTo row0 twoRow twoRowW oneRow)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "RT" => Tree (Event PollOp (RAtom Unit PollOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit PollOp))
local notation "PE" => packedExitType (List.ofFn exitTy)

theorem swapRow_entry' : swapRow.entry = .br 1 .unit := swapRow_entry
theorem swapRow_row0' : swapRow.block 0 = pollTo 1 := swapRow_row0
theorem swapRow_row1' : swapRow.block 1 = row1.code ∧ oneRequestBlock (swapRow.block 1) = false :=
  ⟨swapRow_row1, row1_not_oneRequest⟩
theorem row1_oneRequest' : row1.OneRequest := row1_oneRequest

/-- **The nonzero-row converse on `swapRow`.** -/
theorem swapRow_one_iff :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase swapRowW.typed)
        (FiniteCFG.HasType.erase (chainGraphW InlineExample.one (a := .unit) .unit).typed) ↔
      ∀ ch, ChoiceTotal false ch →
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            swapRow.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            (chainGraph InlineExample.one .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  rowGraph_regionValidity_iff_obs_at QuotientExample.poll_visible exit_nonempty swapRowW 1 row1 swapRow_row1
    row1_oneRequest ⟨.unit, trivial⟩ swapRow_others (fun _ => .unit) (i := 1) (a := .unit) swapRow_entry
    (by decide) .unit (fun _ => rfl)
    (chainGraphW InlineExample.one (a := .unit) .unit) 0 oneRow rfl InlineRowExample.oneRow_oneRequest trivial
    (fun k hk => absurd (Fin.fin_one_eq_zero k) hk) (fun k => by fin_cases k; exact .unit) (i' := 0) (a' := .unit) rfl
    (by decide) .unit (fun _ => rfl) _ _

/-- **`swapRow` is valid against `twoRow`**, by the row permutation alone. -/
theorem swapRow_twoRow_valid :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase twoRowW.typed)
      (FiniteCFG.HasType.erase swapRowW.typed) :=
  permute_valid (Equiv.swap 0 1) twoRowW (i := 0) (a := .unit) rfl (by decide) .unit _ _

/-- **`swapRow` is valid against one poll per iteration.** -/
theorem swapRow_one_valid :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase swapRowW.typed)
      (FiniteCFG.HasType.erase (chainGraphW InlineExample.one (a := .unit) .unit).typed) :=
  repairedRegionValidity_trans (repairedRegionValidity_symm swapRow_twoRow_valid) InlineRowExample.twoRow_one_valid

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.PermuteExample
