module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.RC11.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Lift.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Cerberus.Bmc.GenericExtraction.Cached.Thms
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Preexec WitnessSmt RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat} {w : Choices (a.rows.length+1)}

private theorem liftPassesIff (g : Checked a l tid) (pass : Passes (a.fixed tid) w) :
    Passes (g.metadata.fixed (valuation a)) (g.lift w) ↔
      BaseWitness.checkPreexec (preexec a l tid) (valuation a) (g.candidate (g.lift w)).witness = true := by
  have checks : Cat.RC11.program.evalChecks ((g.metadata.fixed (valuation a)).env (g.lift w)) =
      .ok [true,true,true,true,true] := by
    rw [PreexecSmt.evalChecks_eq g.metadata (valuation a) (g.lift w) false]
    exact (Cat.Cached.evalChecks_eq (g.liftEnv w false) Cat.RC11.program).symm.trans (g.liftChecks pass false)
  unfold Passes
  rw [PreexecSmt.baseCheck_eq g.metadata (valuation a) g.partition, checks]
  exact ⟨And.left, fun h => ⟨h,_,rfl,rfl⟩⟩

theorem pinnedPassesProof (g : Checked a l tid) (bounds : ReadBounds a l)
    (pass : Passes (a.fixed tid) w) : Passes (g.metadata.fixed (valuation a)) (g.lift w) :=
  (liftPassesIff g pass).mpr (g.liftBase bounds pass)

theorem liftScriptIffProof (g : Checked a l tid) (pass : Passes (a.fixed tid) w) :
    g.script.Holds (g.liftModel w) ↔
      BaseWitness.checkPreexec (preexec a l tid) (valuation a) (g.candidate (g.lift w)).witness = true :=
  (script_holds_iff _ (encode_wellTyped _) (encode_represents _)).trans (liftPassesIff g pass)

theorem liftScriptProof (g : Checked a l tid) (bounds : ReadBounds a l)
    (pass : Passes (a.fixed tid) w) : (g.script).Holds (g.liftModel w) :=
  (script_holds_iff _ (encode_wellTyped _) (encode_represents _)).mpr (pinnedPassesProof g bounds pass)

theorem liftModelRfProof (g : Checked a l tid) (pass : Passes (a.fixed tid) w) :
    g.liftModel w (name (g.rankVertex a.guardRank).val) = .int (rankId a.guardSource) ∧
      g.liftModel w (name (g.rankVertex a.resultRank).val) = .int (rankId a.armRank) := by
  have rep := encode_represents (g.lift w)
  have sources := g.liftReadSources pass
  exact ⟨(rep.rf _).trans (by rw [sources.1]; rfl), (rep.rf _).trans (by rw [sources.2]; rfl)⟩

theorem decodeScriptProof (g : Checked a l tid) (display : Bool) {ρ : Silmaril.Logic.Smt.Model}
    (h : g.script.Holds ρ) :
    ∃ (hr : @InRange (ids (preexec a l tid)).length ρ) (view : GenericExtraction.ExecutionView),
      Represents ρ (WitnessSmt.decode ρ hr) ∧ Passes (g.metadata.fixed (valuation a)) (WitnessSmt.decode ρ hr) ∧
        g.extractCached (WitnessSmt.decode ρ hr) display = .ok (.execution view) := by
  obtain ⟨hr, rep, pass⟩ := decode_of_holds (x := g.metadata.fixed (valuation a)) h
  obtain ⟨view, ext⟩ := PreexecSmt.extract_of_passes g.metadata (valuation a) g.partition display _ pass
  exact ⟨hr,view,rep,pass,(GenericExtraction.Cached.extract_eq ..).trans ext⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
