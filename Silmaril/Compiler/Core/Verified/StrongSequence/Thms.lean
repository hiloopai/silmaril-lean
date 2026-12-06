module

public import Silmaril.Compiler.Core.Verified.StrongSequence.Defs
import Silmaril.Proofs.Compiler.Core.StrongSequence

public section

namespace Silmaril.Compile.Core.Verified.StrongSequence

open Silmaril.Cerberus Core Core.Dynamics MemoryTrace.IntSlot
open Bmc.GlobalScalarInit.TypedBranch
open Bmc.GlobalScalarInit (Body)

variable {source : Body} {file : Program} {labels : Labels} {id addr old : Int}

theorem leftSite (left right : List SourceRow) (i : Fin left.length) :
    (parentRows left right).get (leftRank left right i) = embed 0 (left.get i) := leftSiteProof left right i

theorem rightSite (left right : List SourceRow) (i : Fin right.length) :
    (parentRows left right).get (rightRank left right i) = embed 1 (right.get i) := rightSiteProof left right i

theorem leftBeforeRight (left right : List SourceRow) (i : Fin left.length) (j : Fin right.length) :
    leftRank left right i < rightRank left right j := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)

theorem Checked.erased (q : Checked source) : erase 129 source = some q.raw := erasedProof q

/-- Execute the checked strong binder between the actual child plans. The
right input is the left plan's ending memory and latest slot value. -/
theorem Checked.compose (q : Checked source) {env : Env} {k : List Frame} {m mid : Mem.Concrete.State}
    {v : Val} {bs : Bindings} {last : State} {la ra : List SourceRow} {lo ro : List Op}
    (matched : matchPattern q.pat v = some bs)
    (lhs : LocatedPlan file labels id addr q.leftRows la lo
      ⟨.effectExpr q.rawLeft env,.strongBind q.pat q.rawRight env :: k,m⟩ old
      ⟨.value v,.strongBind q.pat q.rawRight env :: k,mid⟩)
    (rhs : LocatedPlan file labels id addr q.rightRows ra ro
      ⟨.effectExpr q.rawRight (extendEnv bs env),k,mid⟩ (finalValue old lo) last) :
    LocatedPlan file labels id addr (parentRows q.leftRows q.rightRows) (parentRows la ra) (lo ++ ro)
      ⟨.effectExpr q.raw env,k,m⟩ old last := composeProof q matched lhs rhs

end Silmaril.Compile.Core.Verified.StrongSequence
