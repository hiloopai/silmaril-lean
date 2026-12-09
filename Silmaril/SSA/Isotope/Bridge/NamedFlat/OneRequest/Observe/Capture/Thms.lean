module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Capture.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.RoundTrip.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Capture.Runs

/-! # Regression: RTL tables whose observations depend on a capture

Two written RTL tables read the capture register `x : unit + unit` at the
entry and exit with it after any terminal reply. `rtlA` has one polling
block; `rtlB` has two, alternating.

**Checked by evaluation.**
- `rtlA_elaborate`, `rtlB_elaborate`: elaboration with the capture `x = 7`
  and exit `9`.
- `rtlA_closed`, `rtlB_closed`: packet closure.
- `rtlA_oneRequest`, `rtlB_oneRequest`: #7939's block certificate.

**Proved without assuming validity.**
- `capture_choiceObs`: for every total choice and every valuation of the
  capture, the actual mutable RTL runs from stores holding it have equal
  typed weak observations. The proof:
  1. specializes each valuation (#7975);
  2. computes the compiled loop bodies explicitly;
  3. relates the two loops by Elgot uniformity, forgetting the block but
     keeping the parameter.
- `capture_valid`: hence the compiled regions are valid
  (`compiledRegionValidity_iff_choiceObs_open`, #7980).

**The capture is observable.** `capture_varies`: from stores holding
different capture values, the observations differ. After one terminal
reply, `rtlA` returns the captured value. So pairing `rtlA` with `rtlB` at
mismatched stores breaks the equality, and the matched-store premise is
not vacuous.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.CaptureExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

theorem rtlA_elaborate' : elaborate rtlA [N 9] ![N 7] = some flatA := rtlA_elaborate
theorem rtlB_elaborate' : elaborate rtlB [N 9] ![N 7] = some flatB := rtlB_elaborate
theorem rtlA_closed' : CFG.Cyclic.RoundTrip.PacketClosed rtlA := rtlA_closed
theorem rtlB_closed' : CFG.Cyclic.RoundTrip.PacketClosed rtlB := rtlB_closed
theorem rtlA_oneRequest' : rtlA.oneRequestBlocks = true := rfl
theorem rtlB_oneRequest' : rtlB.oneRequestBlocks = true := rfl

/-- **All-valuation equality of the actual RTL runs.** -/
theorem capture_choiceObs (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch)
    (ρ : Isotope.Semantics.BoundEnv (CVal Unit PollOp) capCtx)
    (store store' : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp)))
    (hs : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i))
    (hs' : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store' (![N 7] i)) :
    choiceObs false ch rtlA [N 9] store (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) =
      choiceObs false ch rtlB [N 9] store' (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) :=
  capture_choiceObs_proof ch htot ρ store store' hs hs'

/-- **Compiled region validity of the two capture tables.** -/
theorem capture_valid :
    RepairedRegionValidity (false : Bool) (LambdaSSA.FiniteCFG.HasType.erase flatAW.typed)
      (LambdaSSA.FiniteCFG.HasType.erase flatBW.typed) :=
  capture_valid_proof

/-- **The capture is observable**: mismatched stores give different observations. -/
theorem capture_varies (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch)
    (ρ ρ' : Isotope.Semantics.BoundEnv (CVal Unit PollOp) capCtx) (hne : ρ 0 ≠ ρ' 0)
    (store store' : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp)))
    (hs : ∀ i : Fin 1, (encEnv ρ i.val).map ULift.up = store (![N 7] i))
    (hs' : ∀ i : Fin 1, (encEnv ρ' i.val).map ULift.up = store' (![N 7] i)) :
    choiceObs false ch rtlA [N 9] store (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) ≠
      choiceObs false ch rtlB [N 9] store' (packedExitType (List.ofFn (fun _ : Fin 1 => UU))) :=
  capture_varies_proof ch htot ρ ρ' hne store store' hs hs'

end Silmaril.Isotope.Bridge.NamedFlat.CaptureExample
