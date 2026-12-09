module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Example
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Example.Runs

/-! # Regression: two rows with a cross-block jump, one of them inlined

**Checked by evaluation.**
- `twoRow_row'`: row `0` of `twoRow` is the inlined chain.
- `row0_not_oneRequest'`: that row is not a one-request block.
- `row0_jumps'`: its last segment jumps to row `1`.
- The other rows of `twoRow` and of the split normal form `threeSplit` are
  one-request blocks.

**Converse instances, every hypothesis discharged on the actual graphs.**
- `twoRow_threeSplit_iff`: against the split normal form.
- `twoRow_one_iff`: against the one-block polling graph of #8030.

**Computed, without assuming validity** (`twoRow_one_obs'`): the two-row
graph and the one-block polling graph have equal observations under every
total choice. The proof:
1. moves the two-row graph to its split loop along the derivable
   `rowGraph_equiv_split'`;
2. computes the split step's three phases: the passive row `1`, and row
   `0`'s two segments, with the swapped cross-block jump;
3. forgets row and phase by Elgot uniformity.

`twoRow_one_valid`: hence the compiled regions are valid. The
`threeSplit` observations are not computed here.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineRowExample

open RunExample (PollOp)
open InlineExample (exitTy exit_nonempty)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "RT" => Tree (Event PollOp (RAtom Unit PollOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit PollOp))
local notation "PE" => packedExitType (List.ofFn exitTy)

theorem twoRow_row' : twoRow.block 0 = row0.code := twoRow_row
theorem row0_not_oneRequest' : oneRequestBlock row0.code = false := row0_not_oneRequest
theorem row0_jumps' : row0.lastSeg = pollTo 1 := row0_jumps

/-- **The inlined two-row graph against its split normal form.** -/
theorem twoRow_threeSplit_iff :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase twoRowW.typed)
        (FiniteCFG.HasType.erase threeSplitW.typed) ↔
      ∀ ch, ChoiceTotal false ch →
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            twoRow.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            threeSplit.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  rowGraph_regionValidity_iff_obs QuotientExample.poll_visible exit_nonempty twoRowW row0 rfl row0_oneRequest
    ⟨.unit, trivial⟩ twoRow_tail (fun _ => .unit) (i := 0) (a := .unit) rfl (by decide) .unit (fun _ => rfl)
    threeSplitW splitRow rfl splitRow_oneRequest trivial threeSplit_tail (fun _ => .unit) (i' := 0) (a' := .unit) rfl
    (by decide) .unit (fun _ => rfl) _ _

/-- **The inlined two-row graph against the one-block polling graph.** -/
theorem twoRow_one_iff :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase twoRowW.typed)
        (FiniteCFG.HasType.erase (chainGraphW InlineExample.one (a := .unit) .unit).typed) ↔
      ∀ ch, ChoiceTotal false ch →
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            twoRow.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            (chainGraph InlineExample.one .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  rowGraph_regionValidity_iff_obs QuotientExample.poll_visible exit_nonempty twoRowW row0 rfl row0_oneRequest
    ⟨.unit, trivial⟩ twoRow_tail (fun _ => .unit) (i := 0) (a := .unit) rfl (by decide) .unit (fun _ => rfl)
    (chainGraphW InlineExample.one (a := .unit) .unit) oneRow rfl oneRow_oneRequest trivial (fun j => j.elim0)
    (fun j => by fin_cases j; exact .unit) (i' := 0) (a' := .unit) rfl (by decide) .unit (fun _ => rfl) _ _

/-- **Equal observations of the two-row graph and one poll per iteration.** -/
theorem twoRow_one_obs' (ch : LetCase.Structural.Finite.Stop.PureAtom.Choice Unit PollOp) (htot : ChoiceTotal false ch) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
        twoRow.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
        (chainGraph InlineExample.one .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  twoRow_one_obs ch htot

/-- **The inlined two-row graph is valid against one poll per iteration.** -/
theorem twoRow_one_valid :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase twoRowW.typed)
      (FiniteCFG.HasType.erase (chainGraphW InlineExample.one (a := .unit) .unit).typed) :=
  twoRow_one_iff.mpr twoRow_one_obs

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineRowExample
