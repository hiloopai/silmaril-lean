module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.RankedCut.Replay.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.RankedCutReplay

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized.RankedCut

open Core Core.Dynamics Skeleton WitnessSmt WitnessSmt.RankedReplay

variable {c : Capture} {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {u : Upstream} {es : List Emission} {p : Prepared c file seed base} {k : p.Skeleton u es} {t : Nat}

theorem Checked.readerLinks (q : Checked p k t) (labels : Labels) : ∃ m, ReaderLinks q labels m :=
  readerLinksProof q labels

/-- Compose the actual reader links with the local canonical accepted witness. -/
theorem Checked.replays (q : Checked p k t) (labels : Labels) : ∃ m, Completed q labels m :=
  completeProof q labels (fun _ links => q.serial.toLinked.routedAgreement q.canonicalPasses links)

/-- The same ordered observations and defined return for a satisfying model
of the local script. No upstream SMT model or queue is imported. -/
theorem Checked.replays_of_script (q : Checked p k t) (labels : Labels) {ρ : Silmaril.Logic.Smt.Model}
    (ok : (script (fixed p q.operations t)).Holds ρ) : ∃ m, Completed q labels m :=
  completeProof q labels (fun _ links => q.serial.toLinked.routedAgreement_of_script ok links)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Initialized.RankedCut
