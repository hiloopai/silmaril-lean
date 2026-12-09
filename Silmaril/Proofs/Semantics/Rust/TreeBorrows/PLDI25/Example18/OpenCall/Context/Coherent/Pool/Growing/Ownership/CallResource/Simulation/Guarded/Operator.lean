module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Body.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Iris Iris.OFE Iris.BI ProofMode

variable {GF : BundledGFunctors} {Phase : Type}

local bi (IProp GF)

theorem layer_mono (targetStep sourceStep : Step) (world localResources post rec : Assertion GF Phase) :
    BIMonoPred (layer targetStep sourceStep world localResources post rec) where
  mono_pred := by
    intro left right _ _
    iintro #map %p current
    iunfold layer at current
    iunfold layer
    iintro input
    imod current $$ input with result
    imodintro
    iunfold LayerOutcome at result
    iunfold LayerOutcome
    icases result with (base | step)
    · ileft
      iexact base
    · iright
      iunfold Select at step
      iunfold Select
      icases step with ⟨ready, handle⟩
      iframe ready
      iintro %next %actual
      imod handle $$ %next %actual with choice
      imodintro
      icases choice with (stutter | matched)
      · ileft
        iunfold TargetOnly at stutter
        iunfold TargetOnly
        icases stutter with ⟨%phase, input, rest⟩
        iexists phase
        iframe input
        iapply map $$ rest
      · iright
        iexact matched
  mono_pred_ne.ne := by
    intro _ p q same
    obtain rfl := show p = q from same
    exact .rfl

theorem body_contractive (targetStep sourceStep : Step) (world localResources post : Assertion GF Phase) :
    Contractive (body targetStep sourceStep world localResources post) := ⟨by
    intro n x y aligned p
    unfold body bi_least_fixpoint
    refine BI.forall_ne fun _ => BI.wand_ne.ne ?_ .rfl
    refine BI.intuitionistically_ne.ne (BI.forall_ne fun q => BI.wand_ne.ne ?_ .rfl)
    unfold layer LayerOutcome Select Matched
    refine BI.wand_ne.ne .rfl (BIUpdate.bupd_ne.ne ?_)
    refine BI.or_ne.ne .rfl (BI.sep_ne.ne .rfl ?_)
    refine BI.forall_ne fun next => BI.wand_ne.ne .rfl (BIUpdate.bupd_ne.ne ?_)
    refine BI.or_ne.ne .rfl (BI.exists_ne fun phase => BI.exists_ne fun _ => BI.exists_ne fun back => BI.sep_ne.ne .rfl ?_)
    refine Contractive.distLater_dist fun m earlier => BI.sep_ne.ne .rfl ?_
    exact aligned m earlier (q.after phase next back)⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
