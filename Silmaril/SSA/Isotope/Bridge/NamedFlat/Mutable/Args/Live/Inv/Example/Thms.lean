module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Inv.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Live.Inv.Example

/-! # Regression: the exit invariant, per exit

Exit `X` selects `a` and exit `Y` selects `b`.

- `multi_typed'`: `multiR` reaches both exits. Its live-out table types at
  `unit × ((unit + unit) × unit)` for both, derived from the typed source and
  the exit invariant (`multi_inv'`), without checking the live-out table.
- `wrong_inv_rejected'`: `wrongR` rebinds the selected `a` to `()` before `X`,
  which observes it, so the invariant fails. The source itself is typed
  (`wrong_src_typed'`). The rejection is not conservative here: the live-out
  table does not type either (`wrong_attach_untyped'`).
- `ok_typed'`: `okR` makes the same rebinding before `Y`, which observes only
  `b`. The invariant holds and the live-out table types: the irrelevant
  change is not treated as observed.
- `multi_ok_iff'`: the compiled iff for `multiR` and `okR`, from the source
  certificates (`LiveSource.compiledRegionValidity_iff_choiceObsLive_src`).
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.LiveInvExample

open Silmaril.SSA.LambdaRTL
open CFG.Cyclic.LiveOut (attach)
open ObserveExample (N)
open LiveExample (Reg QL)
open LambdaSSA.Acyclic.FlatLetCase (RepairedRegionValidity)
open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

def multiS' : LiveSource Reg Reg QL multiR regs (N 10) (liveNames fields) := multiS
def okS' : LiveSource Reg Reg QL okR regs (N 10) (liveNames fields) := okS

theorem multi_src_typed' : argsTypedD multiR exits regs ptys exitD (fun _ => none) = true := multi_src_typed
theorem wrong_src_typed' : argsTypedD wrongR exits regs ptys exitD (fun _ => none) = true := wrong_src_typed
theorem ok_src_typed' : argsTypedD okR exits regs ptys exitD (fun _ => none) = true := ok_src_typed
theorem multi_inv' : liveInvD multiR regs ptys fields (fun _ => none) = true := multi_inv
theorem ok_inv' : liveInvD okR regs ptys fields (fun _ => none) = true := ok_inv

/-- **The wrong type before an observing exit is rejected.** -/
theorem wrong_inv_rejected' : liveInvD wrongR regs ptys fields (fun _ => none) = false := wrong_inv_rejected

theorem wrong_attach_untyped' :
    argsTypedD (attach (liveNames fields) wrongR) exits regs ptys (liveD exits exitD fields) (fun _ => none) =
      false := wrong_attach_untyped

/-- **Two exits with different selections, typed from the source.** -/
theorem multi_typed' :
    argsTypedD (attach (liveNames fields) multiR) exits regs ptys (liveD exits exitD fields) (fun _ => none) =
      true := multi_typed

/-- **The irrelevant rebinding is accepted.** -/
theorem ok_typed' :
    argsTypedD (attach (liveNames fields) okR) exits regs ptys (liveD exits exitD fields) (fun _ => none) = true :=
  ok_typed

/-- **The compiled iff for two exits, from the source certificates.** -/
theorem multi_ok_iff'
    {g : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) multiR)).blocks.length
      exits.length ((entryIns (N 10) UU regs).map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QL (CFG.Cyclic.Versioning.compile (attach (liveNames fields) okR)).blocks.length
      exits.length ((entryIns (N 10) UU regs).map Prod.fst).length}
    (accepted : compile (attach (liveNames fields) multiR) exits
      (fun i => ((entryIns (N 10) UU regs).map Prod.fst)[i]) = some g)
    (accepted' : compile (attach (liveNames fields) okR) exits
      (fun i => ((entryIns (N 10) UU regs).map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ (entryIns (N 10) UU regs)).toList g.erase
      (List.ofFn (liveD exits exitD fields)))
    (hg' : LambdaSSA.Region.HasType (regsβ (entryIns (N 10) UU regs)).toList g'.erase
      (List.ofFn (liveD exits exitD fields))) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QL) (regsβ (entryIns (N 10) UU regs)),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QL)),
        (∀ i : Fin ((entryIns (N 10) UU regs).map Prod.fst).length,
          (encEnv ρ i.val).map ULift.up = store ((entryIns (N 10) UU regs).map Prod.fst)[i]) →
        (∀ i : Fin ((entryIns (N 10) UU regs).map Prod.fst).length,
          (encEnv ρ i.val).map ULift.up = store' ((entryIns (N 10) UU regs).map Prod.fst)[i]) →
        choiceObsLive false ch multiR exits (liveNames fields) store
            (packedExitType (List.ofFn (liveD exits exitD fields))) =
          choiceObsLive false ch okR exits (liveNames fields) store'
            (packedExitType (List.ofFn (liveD exits exitD fields))) :=
  multi_ok_iff accepted accepted' hg hg'

end Silmaril.Isotope.Bridge.NamedFlat.LiveInvExample
