module

public import Silmaril.Calculi.SSABridge.Dataflow.Thms

/-! # Public clients of the equational comparison -/

public section

namespace Silmaril.Calculi.SSABridge.Dataflow.Checks

open Isotope

private def request : Plan Nat Nat := .request 3 (.input true)

-- Share a pure intermediate in the left arm and an effectful result in the right.
private def before : Program Nat Nat [] :=
  .loop (.request 2 (.share 0 (.fork 1 (.input false) (.input true)))) (.share 0 request)

private def after : Program Nat Nat [] :=
  let p := Plan.node 1 (.input false) (.input true)
  .loop (.request 2 (.node 0 p p)) (.share 0 request)

example : LetParIter.Equiv false .nil before.typing after.typing :=
  (before.par_iff after rfl rfl).mpr rfl

example : SSA.LEqv before.region after.region :=
  (before.region_iff after).mpr rfl

example : LetIter.LocallyNameless.AbortEquiv false .nil .nil
    (toIter before.region.D) (toIter after.region.D) B :=
  (Program.iterD_iff (r := before.region) (s := after.region) before after
    (SSA.Eqv.D_C_app _) (SSA.Eqv.D_C_app _)).mpr
    ((before.region_iff after).mpr rfl)

example : ¬ ∃ v : SSA.Tm (sig Nat Nat) .pure Γ A, SSA.Eqv request.source v.up := by
  rw [Plan.source_representative_iff]
  decide

-- Independent reads need not agree, even at the very same input.
example : ¬ SSA.Eqv (Plan.share 0 request).source (Plan.node 0 request request).source := by
  rw [Plan.duplicate_iff]
  decide

-- The payload and old state are distinguishable even with empty data alphabets.
private def keep : Program Empty Empty [A] := .branch (.input false) (.input true)
private def flip : Program Empty Empty [A] := .branch (.input true) (.input false)

example : ¬ LetCase.LocallyNameless.AbortEquiv false .nil (context [A]) keep.caseCode flip.caseCode B :=
  fun h => (by decide : keep.normal ≠ flip.normal) ((keep.caseAbort_iff flip).mp h)

example : ¬ SSA.LEqv keep.label flip.label := by
  rw [Program.label_iff]
  decide

-- Native derivations may use intermediate terms outside the image.
-- Even then this fork cannot reach any admitted endpoint.
example (x : Program Unit Unit Γ) (hx : x.admitted) :
    ¬ LetParIter.Equiv false .nil Counter.concurrent.typing x.typing :=
  Counter.outside_image x hx

end Silmaril.Calculi.SSABridge.Dataflow.Checks
