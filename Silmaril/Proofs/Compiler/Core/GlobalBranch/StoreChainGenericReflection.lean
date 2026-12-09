module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Reflection.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Lift.Thms
import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Preexec WitnessSmt RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat} {w : Choices (a.rows.length+1)}
  {z : Choices (ids (preexec a l tid)).length} {ρ : Silmaril.Logic.Smt.Model}

theorem activeReadAgreementProof (g : Checked a l tid) (pinned : Passes (g.metadata.fixed (valuation a)) z)
    (repr : Represents ρ z) (localPass : Passes (a.fixed tid) w) : g.ActiveReadAgreement ρ z w := by
  have selector (r : Rank a.rows.length) (act : (a.fixed tid).active r = true)
      (rd : ((a.fixed tid).kind r).isRead = true) : z.rf (g.rankVertex r) = g.rankVertex (w.rf r) :=
    (g.candidateLatest (display := false) pinned r act rd).unique (g.localLatest localPass r act rd)
  refine ⟨selector,?_,?_⟩
  · intro r act rd
    rw [repr.rf,selector r act rd]
    rfl
  · intro r act rd
    rw [selector r act rd,← g.liftRf r act rd]
    exact g.liftValues localPass r act rd

theorem reflectedExecutionProof (g : Checked a l tid) (h : g.script.Holds ρ)
    (localPass : Passes (a.fixed tid) w) (display : Bool) :
    ∃ (hr : @InRange (ids (preexec a l tid)).length ρ) (view : GenericExtraction.ExecutionView),
      let z := WitnessSmt.decode ρ hr
      Represents ρ z ∧ Passes (g.metadata.fixed (valuation a)) z ∧ g.ActiveReadAgreement ρ z w ∧
        g.extractCached z display = .ok (.execution view) ∧ view.raceFree = true ∧
        (rankId a.guardSource,rankId a.guardRank) ∈ view.witness.rf ∧
        (rankId a.armRank,rankId a.resultRank) ∈ view.witness.rf := by
  obtain ⟨hr,_,repr,pass,_⟩ := g.decodeScript display h
  obtain ⟨view,report⟩ := g.candidateExtraction pass localPass display
  exact ⟨hr,view,repr,pass,activeReadAgreementProof g pass repr localPass,report⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
