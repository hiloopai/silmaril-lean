module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.PrefixExecution

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed

open Core Core.Dynamics Core.MemoryTrace.IntSlot

/-- The accepted typed prefix gives a store link at the actual child of the
strong binder, with the initialized footprint for the stored value. -/
theorem Selected.linkPrefix {p : TypedProfile.FileProjection} (q : Selected p) {file : Program}
    {labels : Labels} {env : Env} {m : Mem.Concrete.State} {id addr old : Int}
    (lookup : env.lookup p.global.name = some (.object (.pointer (.allocated id addr))))
    (init : Mem.Concrete.InitializedInt.Holds m id addr old) :
    ∃ mid, ∃ fits : Mem.Concrete.IntRange q.value,
      LinkedStep file labels id addr (.write q.value fits) old
        ⟨.effectExpr q.node.rawLeft env,.strongBind q.node.pat q.node.rawRight env :: q.stack,m⟩
        ⟨.value .unit,.strongBind q.node.pat q.node.rawRight env :: q.stack,mid⟩ ∧
      Mem.Concrete.InitializedInt.Holds mid id addr q.value := linkPrefixProof q lookup init

/-- Replay the checked store into the selected initialized slot and resume the
actual erased suffix under the enclosing procedure's saved-label map. -/
theorem Selected.execute {p : TypedProfile.FileProjection} (q : Selected p) {file : Program}
    {labels : Labels} {env : Env} {m : Mem.Concrete.State} {id addr old : Int}
    (lookup : env.lookup p.global.name = some (.object (.pointer (.allocated id addr))))
    (init : Mem.Concrete.InitializedInt.Holds m id addr old) :
    ∃ mid, ∃ fits : Mem.Concrete.IntRange q.value,
      RoutedPlan file labels id addr (q.entry env m) old [.write q.value fits] (q.suffixEntry env mid) ∧
      Mem.Concrete.InitializedInt.Holds mid id addr q.value := executeProof q lookup init

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed
