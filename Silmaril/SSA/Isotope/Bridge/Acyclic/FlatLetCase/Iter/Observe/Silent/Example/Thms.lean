module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Graph.RegionValidity.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Silent.Example

/-! # Regression: a silent forwarding chain before a visible request

**Checked by evaluation** (`decide`):
- rows `0` and `1` of `silG` are silent, and row `2`, the poll, is not;
- ranks `2, 1, 0` form a silent ranking, and `[0, 1]` lists every silent
  row in decreasing rank;
- after inlining `[0, 1]`, the entry is `onePoll`'s entry with its jump
  reindexed to row `2`, and row `2` is `onePoll`'s row (`rfl`).

**Derived** (LetIter `Equiv`, with no observation premise):
- `silG_onePoll'`: the two silent rows are eliminated;
- `onePoll_chain'`: `onePoll`'s pure entry prefix computes to the plain
  jump into the polling row;
- `silG_chain`: `silG` is equivalent to the one-block polling graph.

The ordered exit (exit `0` with `()`) is unchanged. The next observable
request from the entry is the poll.

**Consequences.**
- `silG_valid`: `silG` is repaired-valid against the one-block polling
  graph.
- `silG_obs`: under every total choice, their original flat runs have equal
  typed weak observations. These observations record a pending request's
  operand, so an operand followed by divergence is not forgotten.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SilentExample

open RunExample (PollOp)
open InlineExample (exitTy)
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Elgot.ITree (Tree)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "PE" => packedExitType (List.ofFn exitTy)
local notation "RT" => Tree (Event PollOp (RAtom Unit PollOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit PollOp))

theorem silG_silent' : Silent silG 0 ∧ Silent silG 1 ∧ ¬ Silent silG 2 := silG_silent
theorem silG_rank' : SilentRank silG rank := silG_rank

/-- After ranked inlining, the entry jumps to no silent row. -/
theorem silG_noSilent : ∀ t ∈ targets (silG.inlineEntries [0, 1]).entry, ¬ Silent silG t :=
  inlineEntries_noSilent' silG_rank [0, 1] silG_ranksDown (by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact silG_silent.1
    · exact silG_silent.2.1) silG_all

theorem silG_onePoll' :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm silG silR)
      (graphTm onePoll fun _ => Un) PE :=
  silG_onePoll

theorem onePoll_chain' :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (graphTm onePoll fun _ => Un) (graphTm (chainGraph InlineExample.one .unit) ![Un]) PE :=
  onePoll_chain

/-- **The silent chain disappears**: `silG` is the one-block polling graph. -/
theorem silG_chain :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil (graphTm silG silR)
      (graphTm (chainGraph InlineExample.one .unit) ![Un]) PE :=
  silG_onePoll.trans onePoll_chain

/-- **Validity, by derivation.** -/
theorem silG_valid :
    RepairedRegionValidity (false : Bool) (FiniteCFG.HasType.erase silW.typed)
      (FiniteCFG.HasType.erase (chainGraphW InlineExample.one (a := .unit) .unit).typed) :=
  (silW.regionValidity_iff_iterAbortEquiv (false : Bool) (chainGraphW InlineExample.one (a := .unit) .unit) _ _).mpr
    (.equiv silG_chain)

/-- **Equal observations under every total choice**, by soundness. -/
theorem silG_obs (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
        silG.erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) =
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
        (chainGraph InlineExample.one .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) : RT)) :=
  silW.region_obs_eq_of_regionValidity htot (chainGraphW InlineExample.one (a := .unit) .unit) _ _ silG_valid env₀

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.SilentExample
