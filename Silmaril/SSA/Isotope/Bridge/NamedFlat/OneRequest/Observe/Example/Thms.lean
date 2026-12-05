module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Example.Thms
public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.RoundTrip.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Example
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Example

/-! # Regression: the scoped RTL converse on written RTL tables

The written named RTL tables `rtl3` (three polling blocks) and `rtl1` (one
polling block) are checked as follows:
- `rtl3_elaborate`, `rtl1_elaborate`: `elaborate` turns them exactly into
  the flat graphs `poll3G` and `poll1G`;
- `rtl3_closed`, `rtl1_closed`: they are packet-closed, by evaluation;
- their blocks are one-request (`rfl`).

`rtl3_rtl1_iff` instantiates `compiledRegionValidity_iff_choiceObs`.
Validity of the compiled regions is equivalent to equality of the typed
weak observations of the two tables' actual mutable RTL runs under every
total choice, from any register stores.

The observation premise is then discharged independently:
- `rtl3_rtl1_choiceObs`: the two tables' actual RTL runs have equal typed
  weak observations under every total choice. The proof computes the
  compiled loops' bodies explicitly (`body3_step`, `body1_step`), reaches
  them through the structural equations `graphTm ≡ loop`, and relates the
  loops by Elgot uniformity with the phase forgotten (`iter3_iter1`).
  Neither validity nor `AbortEquiv` of the two programs is assumed.
- `rtl3_rtl1_valid`: the compiled regions of the two RTL tables are
  therefore valid in the repaired class (compiled region validity, #7686).
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.ObserveExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.RunExample (PollOp)
open LambdaSSA.Acyclic.FlatLetCase.OneRequestExample (poll3G poll1G poll3W poll1W)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom)

theorem rtl3_elaborate' : elaborate rtl3 [N 9] Fin.elim0 = some poll3G := rtl3_elaborate

theorem rtl1_elaborate' : elaborate rtl1 [N 9] Fin.elim0 = some poll1G := rtl1_elaborate

theorem rtl3_closed' : CFG.Cyclic.RoundTrip.PacketClosed rtl3 := rtl3_closed

theorem rtl1_closed' : CFG.Cyclic.RoundTrip.PacketClosed rtl1 := rtl1_closed

/-- **The scoped RTL converse on two written RTL tables.** -/
theorem rtl3_rtl1_iff (store store' : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp))) :
    RepairedRegionValidity (false : Bool) poll3W.typed.erase poll1W.typed.erase ↔
      ∀ ch, ChoiceTotal false ch →
        choiceObs false ch rtl3 [N 9] store (packedExitType (List.ofFn (fun _ : Fin 1 => (Ty.unit : Ty Unit)))) =
          choiceObs false ch rtl1 [N 9] store' (packedExitType (List.ofFn (fun _ : Fin 1 => (Ty.unit : Ty Unit)))) :=
  compiledRegionValidity_iff_choiceObs QuotientExample.poll_visible rtl3 rtl1 [N 9] rtl3_elaborate rtl1_elaborate
    rtl3_closed rtl1_closed rfl rfl poll3W poll1W _ _ (fun _ => .unit) (fun _ => .unit)
    (i := 0) (a := .unit) rfl (by decide) (.unit) (v := ()) (fun _ => rfl)
    (i' := 0) (a' := .unit) rfl (by decide) (.unit) (v' := ()) (fun _ => rfl) store store'

/-- **Equal typed weak observations of the actual RTL runs.** -/
theorem rtl3_rtl1_choiceObs (ch : LetCase.Structural.Finite.Stop.PureAtom.Choice Unit PollOp)
    (htot : ChoiceTotal false ch) (store store' : ULift.{1} Nat → Value (ULift.{1} (RAtom Unit PollOp))) :
    choiceObs false ch rtl3 [N 9] store (packedExitType (List.ofFn (fun _ : Fin 1 => (Ty.unit : Ty Unit)))) =
      choiceObs false ch rtl1 [N 9] store' (packedExitType (List.ofFn (fun _ : Fin 1 => (Ty.unit : Ty Unit)))) :=
  rtl3_rtl1_choiceObs_proof ch htot store store'

/-- **Compiled region validity of the two RTL polling tables.** -/
theorem rtl3_rtl1_valid : RepairedRegionValidity (false : Bool) poll3W.typed.erase poll1W.typed.erase :=
  (rtl3_rtl1_iff (fun _ => .unit) (fun _ => .unit)).mpr fun ch htot => rtl3_rtl1_choiceObs ch htot _ _

end Silmaril.Isotope.Bridge.NamedFlat.ObserveExample
