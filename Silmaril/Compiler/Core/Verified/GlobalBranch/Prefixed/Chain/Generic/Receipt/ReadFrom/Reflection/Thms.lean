module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Receipt.ReadFrom.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Lift.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt

open Skeleton Core Core.Dynamics Preexec PreexecCat WitnessSmt
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Checked a l tid} {u : Upstream} {es : List Emission}
  {k : Static g u es} {pm : Projected.Capture} {r : Enumerator.Capture}
  {cat : CatSource.Capture} {deps : Dependencies.Capture} {n : Nat}

/-- An arbitrary satisfying model of the local, specialized pinned script
selects the forced guard writer. A successful receipt comparison for the
canonical lift therefore transfers to this decoded selector. No equality of
models, clock values, or inactive selectors is assumed. -/
theorem Sample.readFromSelector_of_holds (s : Sample k pm r cat deps n)
    {ρ : Silmaril.Logic.Smt.Model} (holds : g.script.Holds ρ) {sourceId : Nat}
    (captured : s.readFromSelector
      (g.lift (RankedReplay.canonical a.carrier (a.fixed tid))) (g.rankVertex a.guardRank) = some sourceId) :
    ∃ hr : @WitnessSmt.InRange (ids (preexec a l tid)).length ρ,
      let decoded := WitnessSmt.decode ρ hr
      decoded.rf (g.rankVertex a.guardRank) = g.rankVertex a.guardSource ∧
        s.readFromSelector decoded (g.rankVertex a.guardRank) = some sourceId := by
  obtain ⟨hr, _, _, _, agree, _, _, _, _⟩ := g.reflectScript holds (a.canonicalPasses tid) false
  have eq := (GuardJoin.selected_pinned g (a.canonicalPasses tid) agree).1
  exact ⟨hr, eq, by simpa only [Sample.readFromSelector, eq,
    (g.liftReadSources (a.canonicalPasses tid)).1] using captured⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.Receipt
