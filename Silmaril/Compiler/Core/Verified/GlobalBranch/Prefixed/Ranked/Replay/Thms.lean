module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Ranked.Replay.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Ranked.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.PrefixedRankedReplay
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Routed.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Ranked

open Core Core.Dynamics Bmc.WitnessSmt Bmc.WitnessSmt.RankedReplay
open Silmaril.Compile.Core.Verified.ConvInt
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {q : Selected p} {s : CheckedSuffix q}
  {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {slot : Initializer.SlotRun p.global file seed base}

theorem Projection.rolePaths (a : Projection s slot) :
    a.path a.leadingRank = (.reader,[0,0]) ∧ a.path a.guardRank = (.reader,1 :: q.suffix.guardPath) ∧
    a.path a.yesRank = (.reader,1 :: q.suffix.yesPath) ∧ a.path a.noRank = (.reader,1 :: q.suffix.noPath) ∧
    a.path a.resultRank = (.reader,1 :: q.suffix.resultPath) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Projection.activeRows (a : Projection s slot) (tid : Nat) :
    Carrier.rows (a.fixed tid) = [a.leadingRank,a.guardRank,a.armRank,a.resultRank] := activeRowsProof a tid

theorem Projection.rankedLinks (a : Projection s slot) (tid : Nat) (labels : Labels)
    (integerRuntime : isConvInt file q.suffix.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.suffix.integerConverter = true) :
    ∃ final, a.Links tid labels final := rankedLinksProof a tid labels integerRuntime loadedRuntime

/-- Only the two active read selectors are characterized. This does not
constrain unused RF selectors or establish uniqueness of clocks. -/
theorem Projection.readSources (a : Projection s slot) {tid : Nat} {w : Choices (a.rows.length+1)}
    (pass : Passes (a.fixed tid) w) : w.rf a.guardRank = a.leadingRank ∧ w.rf a.resultRank = a.armRank :=
  rfProof a pass

theorem Projection.replays (a : Projection s slot) (tid : Nat) (labels : Labels)
    (integerRuntime : isConvInt file q.suffix.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.suffix.integerConverter = true) :
    ∃ m, Agreement a tid labels (a.serial tid).toLinked m :=
  agreementProof a tid labels integerRuntime loadedRuntime
    (fun _ links => (a.serial tid).toLinked.routedAgreement (a.canonicalPasses tid) links)

/-- Check one local SMT assignment, retaining representation of its decoded
choices. The Raw trace is for those fixed inputs, not a separate solver model. -/
theorem Projection.replays_of_script (a : Projection s slot) (tid : Nat) (labels : Labels)
    {ρ : Silmaril.Logic.Smt.Model} (ok : (script (a.fixed tid)).Holds ρ)
    (integerRuntime : isConvInt file q.suffix.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.suffix.integerConverter = true) :
    ∃ w, Represents ρ w ∧ Passes (a.fixed tid) w ∧ w.rf a.guardRank = a.leadingRank ∧
      w.rf a.resultRank = a.armRank ∧ ∃ m, Agreement a tid labels (a.serial tid).toLinked m := by
  obtain ⟨_,rep,pass⟩ := decode_of_holds ok
  exact ⟨_,rep,pass,(a.readSources pass).1,(a.readSources pass).2,
    agreementProof a tid labels integerRuntime loadedRuntime
      (fun _ links => (a.serial tid).toLinked.routedAgreement_of_script ok links)⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Ranked
