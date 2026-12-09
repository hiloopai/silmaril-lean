module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Replay.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainRankedReplay

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Ranked.Projection

open Core Core.Dynamics Bmc.WitnessSmt Bmc.WitnessSmt.RankedReplay
open Silmaril.Compile.Core.Verified.ConvInt
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {fuel : Nat} {q : Selected p fuel} {slot : Initializer.SlotRun p.global file seed base}

theorem rankedLinks (a : Projection q slot) (tid : Nat) (labels : Labels)
    (integerRuntime : isConvInt file q.body.spine.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.body.spine.reader.integerConverter = true) :
    ∃ final, a.Links tid labels final := rankedLinksProof a tid labels integerRuntime loadedRuntime

/-- Replay the actual assigned links for the given accepted local witness. -/
theorem replays_of_passes (a : Projection q slot) (tid : Nat) (labels : Labels)
    {w : Choices (a.rows.length+1)} (pass : Passes (a.fixed tid) w)
    (integerRuntime : isConvInt file q.body.spine.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.body.spine.reader.integerConverter = true) :
    ∃ final, a.Agreement tid labels w final := agreementProof a tid labels pass integerRuntime loadedRuntime

theorem replays (a : Projection q slot) (tid : Nat) (labels : Labels)
    (integerRuntime : isConvInt file q.body.spine.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.body.spine.reader.integerConverter = true) :
    ∃ final, a.Agreement tid labels (canonical a.carrier (a.fixed tid)) final :=
  a.replays_of_passes tid labels (a.canonicalPasses tid) integerRuntime loadedRuntime

/-- Reflection retains the choices of the supplied assignment; the same
choices used for replay carry the two active RF equations in `Agreement`. -/
theorem replays_of_script (a : Projection q slot) (tid : Nat) (labels : Labels) {ρ : Silmaril.Logic.Smt.Model}
    (ok : (script (a.fixed tid)).Holds ρ)
    (integerRuntime : isConvInt file q.body.spine.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.body.spine.reader.integerConverter = true) :
    ∃ w : Choices (a.rows.length+1), Represents ρ w ∧ Passes (a.fixed tid) w ∧ ∃ final, a.Agreement tid labels w final := by
  obtain ⟨w,repr,pass,_,_⟩ := a.readSources_of_script ok
  exact ⟨w,repr,pass,a.replays_of_passes tid labels pass integerRuntime loadedRuntime⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Ranked.Projection
