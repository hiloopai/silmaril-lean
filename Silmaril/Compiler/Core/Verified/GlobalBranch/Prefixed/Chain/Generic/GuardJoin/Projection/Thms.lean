module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Alignment.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainProjectedOrder

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core Core.Dynamics Preexec WitnessSmt RankedReplay Producer
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {z : Choices (ids (preexec a l tid)).length}

/-- Compare both partitions in supplied order, and compare the projected
ordinary `po` lists without dropping inactive positions or duplicates.
The last clause excludes Create from both endpoints (and the explicit
initializer Store from targets). Scoped thread 0 and the generic ordinary
thread `tid` agree on tests, not as numeric tags. -/
theorem projected_alignment (g : Checked a l tid) (u : Inputs) (unique : UniqueUIDs a u) (n : Nat)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source)
    (h : run g z u _ = some o) (cut : Cut a o.scope n) :
    o.projected.initial.map ActionMap.Row.id = [0] ∧
    o.projected.ordinary.map ActionMap.Row.id = (preexec a l tid).actions.map Action.id ∧
    o.projected.po = (preexec a l tid).po ∧
    (∀ x y, (x,y) ∈ o.projected.po → 1 ≤ x ∧ 2 ≤ y) :=
  projectedAlignmentProof g u unique n o h cut

/-- Checked view exposing agreement on raw and projected order. It does
not compare the final map, partition, or either final order as a check. -/
def projectedRun (g : Checked a l tid) (z : Choices (ids (preexec a l tid)).length)
    (u : Inputs) (n : Nat) : Option {o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source //
      o.reader.actions = inventory a tid ∧ o.raw.prod = (source a l tid).order ∧
      o.projected.initial.map ActionMap.Row.id = [0] ∧
      o.projected.ordinary.map ActionMap.Row.id = (preexec a l tid).actions.map Action.id ∧
      o.projected.po = (preexec a l tid).po} := do
  let ⟨unique⟩ ← checkUIDs a u
  let ⟨o,h⟩ ← (run g z u _).attach
  let ⟨cut⟩ ← checkCut a o.scope n
  let raw := run_alignment g u unique n o h cut
  let projected := projected_alignment g u unique n o h cut
  return ⟨o,raw.1,raw.2,projected.1,projected.2.1,projected.2.2.1⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
