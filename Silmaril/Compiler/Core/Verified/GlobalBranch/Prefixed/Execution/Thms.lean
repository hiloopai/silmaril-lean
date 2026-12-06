module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.PrefixExecution

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed

open Core Core.Dynamics Core.MemoryTrace.IntSlot

theorem storeFits {body : Body} {raw : EE} {global : Sym} {value : Int} {budget : Nat}
    (checked : storeValue global body = some value) (erased : erase budget body = some raw) :
    Mem.Concrete.IntRange value := storeFitsProof checked erased

/-- Execute the exact erased child of a checked literal store at any admitted
scan budget. The supplied continuation is preserved by the bound return. -/
theorem typedStoreLink {file : Program} {labels : Labels} {m : Mem.Concrete.State} {old id addr value : Int}
    {global : Sym} {body : Body} {raw : EE} {budget : Nat} {env : Env} {k : List Frame}
    (checked : storeValue global body = some value) (erased : erase budget body = some raw)
    (lookup : env.lookup global = some (.object (.pointer (.allocated id addr))))
    (init : Mem.Concrete.InitializedInt.Holds m id addr old) :
    ∃ mid, ∃ fits : Mem.Concrete.IntRange value,
      LinkedStep file labels id addr (.write value fits) old
        ⟨.effectExpr raw env,k,m⟩ ⟨.value .unit,k,mid⟩ ∧
      Mem.Concrete.InitializedInt.Holds mid id addr value := typedStoreProof checked erased lookup init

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
