module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Control.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Projection.Thms
import Silmaril.Proofs.Compiler.Core.GlobalBranch.StoreChainCtrlAlignment

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core.Dynamics Producer Preexec WitnessSmt
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {z : Choices (ids (preexec a l tid)).length}

/-- Ordered control dependencies at two separate stages: raw taint
candidates, and static projection against ordinary `po`. Both arms remain;
this is not the activity-restricted relation or an SMT/CAT parity claim. -/
theorem ctrl_alignment (g : Checked a l tid) (u : Inputs) (unique : UniqueUIDs a u) (n : Nat)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source)
    (h : run g z u _ = some o) (cut : Cut a o.scope n) (tc : CtrlCut a u n o) :
    o.raw.deps.ctrl = (source a l tid).deps.ctrl ∧ o.projected.deps.ctrl = (preexec a l tid).ctrl :=
  ctrlAlignmentProof g u unique n o h cut tc

/-- The normalized static list keeps the no arm before the yes arm,
including when one arm is inactive. -/
theorem static_ctrl (g : Checked a l tid) :
    (preexec a l tid).ctrl = [(guardId a,noId a),(guardId a,yesId a)] :=
  g.inventory.ctrl_eq.trans rfl

/-- Check local cuts and derive ordered control agreement without checking
whole dependency outputs. Also retain the existing raw and projected order
alignment on the same successful run. -/
def controlRun (g : Checked a l tid) (z : Choices (ids (preexec a l tid)).length)
    (u : Inputs) (n : Nat) : Option {o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source //
      o.reader.actions = inventory a tid ∧ o.raw.prod = (source a l tid).order ∧
      o.projected.initial.map ActionMap.Row.id = [0] ∧
      o.projected.ordinary.map ActionMap.Row.id = (preexec a l tid).actions.map Action.id ∧
      o.projected.po = (preexec a l tid).po ∧
      o.raw.deps.ctrl = (source a l tid).deps.ctrl ∧ o.projected.deps.ctrl = (preexec a l tid).ctrl} := do
  let ⟨unique⟩ ← checkUIDs a u
  let ⟨o,h⟩ ← (run g z u _).attach
  let ⟨cut⟩ ← checkCut a o.scope n
  let ⟨tc⟩ ← checkCtrlCut a u n o
  let raw := run_alignment g u unique n o h cut
  let projected := projected_alignment g u unique n o h cut
  let ctrl := ctrl_alignment g u unique n o h cut tc
  return ⟨o,raw.1,raw.2,projected.1,projected.2.1,projected.2.2.1,ctrl⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
