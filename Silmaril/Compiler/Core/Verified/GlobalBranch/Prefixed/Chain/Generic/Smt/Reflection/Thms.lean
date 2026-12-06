module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Reflection.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Replay.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainGenericReflection
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Core.MemoryTrace.IntSlot Preexec WitnessSmt RankedReplay
open Silmaril.Compile.Core.Verified.ConvInt
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat} {w : Choices (a.rows.length+1)}
  {z : Choices (ids (preexec a l tid)).length} {ρ : Silmaril.Logic.Smt.Model}

/-- Pinned coherence and the checked ordered slot force latest sources for
any passing pinned choices. No premise on the chosen clock values or RF table. -/
theorem Checked.activeReadAgreement (g : Checked a l tid) (pinned : Passes (g.metadata.fixed (valuation a)) z)
    (repr : Represents ρ z) (localPass : Passes (a.fixed tid) w) : g.ActiveReadAgreement ρ z w :=
  activeReadAgreementProof g pinned repr localPass

/-- Decode an arbitrary satisfying assignment and relate its active
observations to any accepted local witness. The cache reports on the decoded
choices, not the lift of that local witness. -/
theorem Checked.reflectScript (g : Checked a l tid) (h : g.script.Holds ρ)
    (localPass : Passes (a.fixed tid) w) (display : Bool) :
    ∃ (hr : @InRange (ids (preexec a l tid)).length ρ) (view : GenericExtraction.ExecutionView),
      let z := WitnessSmt.decode ρ hr
      Represents ρ z ∧ Passes (g.metadata.fixed (valuation a)) z ∧ g.ActiveReadAgreement ρ z w ∧
        g.extractCached z display = .ok (.execution view) ∧ view.raceFree = true ∧
        (rankId a.guardSource,rankId a.guardRank) ∈ view.witness.rf ∧
        (rankId a.armRank,rankId a.resultRank) ∈ view.witness.rf := reflectedExecutionProof g h localPass display

/-- Replay a locally accepted witness with the decoded model's active read
observations. The local witness is constructed independently of its clocks. -/
theorem Checked.replays_of_pinned_script (g : Checked a l tid) (h : g.script.Holds ρ) (labels : Labels)
    (integerRuntime : isConvInt file q.body.spine.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.body.spine.reader.integerConverter = true) :
    ∃ (hr : @InRange (ids (preexec a l tid)).length ρ) (w : Choices (a.rows.length+1)) (view : GenericExtraction.ExecutionView),
      let z := WitnessSmt.decode ρ hr
      Passes (a.fixed tid) w ∧ g.ActiveReadAgreement ρ z w ∧
      g.extractCached z false = .ok (.execution view) ∧ view.raceFree = true ∧
      ∃ final, a.Agreement tid labels w final := by
  obtain ⟨hr,view,_,_,reads,extract,race,_,_⟩ := g.reflectScript h (a.canonicalPasses tid) false
  exact ⟨hr,_,view,a.canonicalPasses tid,reads,extract,race,a.replays tid labels integerRuntime loadedRuntime⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
