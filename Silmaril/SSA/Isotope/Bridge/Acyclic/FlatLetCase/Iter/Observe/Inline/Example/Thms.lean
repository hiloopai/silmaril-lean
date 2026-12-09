module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Example
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Example.Runs

/-! # Regression: polling up to twice per iteration in one flat block

**Checked by evaluation.**
- `two_code'`: inlining two polling segments gives the written block
  `twoBlock`.
- `two_not_oneRequest'`: that block is *not* a one-request block, so
  #7926/#7939 do not cover it.
- Every segment, and every block of the split normal form `splitTwo`, is
  a one-request block.

**Converse instances, with every hypothesis discharged on the actual
graphs.**
- `splitTwo_two_iff`: the split two-block one-request graph against the
  inlined single block.
- `one_two_iff`: polling once per iteration against polling up to twice
  per iteration, both as single blocks.

In each, compiled region validity holds iff the flat runs have equal typed
weak observations under every total choice.

**Computed, without assuming validity** (`one_two_obs`): polling once and
polling up to twice per iteration have equal observations under every
total choice. The proof:
1. moves each run to its batched loop along the derivable
   `chainGraph_equiv_batch`;
2. splits the two-poll loop by #7888;
3. computes both one-request steps;
4. forgets the phase by Elgot uniformity.

`one_two_valid`: hence the compiled regions are valid, derived through
`one_two_iff`. The `splitTwo` observations are not computed here.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineExample

open RunExample (PollOp)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "RT" => Tree (Event PollOp (RAtom Unit PollOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit PollOp))
local notation "PE" => packedExitType (List.ofFn exitTy)

theorem two_code' : two.code = twoBlock := two_code
theorem two_not_oneRequest' : oneRequestBlock two.code = false := two_not_oneRequest
theorem pollSeg_oneRequest : oneRequestBlock pollSeg = true := rfl
theorem splitTwo_oneRequest' (j : Fin 2) : oneRequestBlock (splitTwo.block j) = true := splitTwo_oneRequest j

/-- **The split normal form against the inlined block.** -/
theorem splitTwo_two_iff :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase splitTwoW.typed)
        (FiniteCFG.HasType.erase (chainGraphW two (a := .unit) .unit).typed) ↔
      ∀ ch, ChoiceTotal false ch →
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            splitTwo.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            (chainGraph two .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  oneRequest_chainGraph_regionValidity_iff_obs QuotientExample.poll_visible exit_nonempty splitTwoW (fun _ => .unit)
    splitTwo_oneRequest (i := 0) (b := .unit) rfl (by decide) .unit (fun _ => rfl) two .unit ⟨.unit, trivial⟩
    two_oneRequest .unit (fun _ => rfl) _ _

/-- **Polling once against polling up to twice per iteration.** -/
theorem one_two_iff :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase (chainGraphW one (a := .unit) .unit).typed)
        (FiniteCFG.HasType.erase (chainGraphW two (a := .unit) .unit).typed) ↔
      ∀ ch, ChoiceTotal false ch →
        obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            (chainGraph one .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
          obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
            (chainGraph two .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  chainGraph_regionValidity_iff_obs QuotientExample.poll_visible exit_nonempty one two .unit .unit trivial
    ⟨.unit, trivial⟩ one_oneRequest two_oneRequest .unit .unit (fun _ => rfl) (fun _ => rfl) _ _

/-- **Equal observations of the one-poll and two-poll blocks.** -/
theorem one_two_obs' (ch : LetCase.Structural.Finite.Stop.PureAtom.Choice Unit PollOp) (htot : ChoiceTotal false ch) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
        (chainGraph one .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
        (chainGraph two .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  one_two_obs ch htot

/-- **Polling once equals polling up to twice per iteration**, as compiled
region validity of the two single-block graphs. -/
theorem one_two_valid :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase (chainGraphW one (a := .unit) .unit).typed)
      (FiniteCFG.HasType.erase (chainGraphW two (a := .unit) .unit).typed) :=
  one_two_iff.mpr one_two_obs

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineExample
