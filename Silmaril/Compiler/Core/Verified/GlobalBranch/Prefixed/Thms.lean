module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Prefixed

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed

open Core Core.Dynamics Core.MemoryTrace.IntSlot

variable {p : TypedProfile.FileProjection}

theorem Selected.suffixRows (q : Selected p) : q.node.rightRows = ReaderRows q.suffix := suffixRowsProof q

theorem Selected.sourceRows (q : Selected p) : sites 129 [] q.source = some q.rows := sourceRowsProof q

theorem Selected.rawRows (q : Selected p) : sites 129 [] q.node.raw = some q.rows := rawRowsProof q

/-- Entry carries the enclosing procedure's labels. In this fragment only,
the independently checked prefix contributes no saved labels. -/
theorem Selected.stack_eq (q : Selected p) :
    q.stack = [.procedureReturn (Map.ofList (saves q.node.rawRight).reverse)] := stackProof q

/-- A typed store link ends at the exact suffix entry with the outer label
map, unchanged lexical environment and the post-store slot value. -/
theorem Selected.handoff (q : Selected p) {file : Program} {labels : Labels} {id addr old : Int}
    {env : Env} {m mid : Mem.Concrete.State} (fits : Mem.Concrete.IntRange q.value)
    (before : Mem.Concrete.InitializedInt.Holds m id addr old)
    (after : Mem.Concrete.InitializedInt.Holds mid id addr q.value)
    (leaf : LinkedStep file labels id addr (.write q.value fits) old
      ⟨.effectExpr q.node.rawLeft env,.strongBind q.node.pat q.node.rawRight env :: q.stack,m⟩
      ⟨.value .unit,.strongBind q.node.pat q.node.rawRight env :: q.stack,mid⟩) :
    RoutedPlan file labels id addr (q.entry env m) old [.write q.value fits] (q.suffixEntry env mid) :=
  handoffProof q fits before after leaf

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed
