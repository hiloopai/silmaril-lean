module

public import Silmaril.Compiler.Core.Verified.StrongSequence.Defs
import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Routed.Thms

public section

namespace Silmaril.Compile.Core.Verified.StrongSequence

open Silmaril.Cerberus Core Core.Dynamics MemoryTrace IntSlot
open Bmc.GlobalScalarInit.TypedBranch
open Bmc.GlobalScalarInit (Body)

variable {source : Body} {file : Program} {labels : Labels} {id addr old : Int}

theorem leftSiteProof (left right : List SourceRow) (i : Fin left.length) :
    (parentRows left right).get (leftRank left right i) = embed 0 (left.get i) := by
  have h : i.val < (left.map (embed 0)).length := by simp
  change (left.map (embed 0) ++ right.map (embed 1))[i.val]'(by simp; omega) = _
  simp [List.getElem_append_left h]

theorem rightSiteProof (left right : List SourceRow) (i : Fin right.length) :
    (parentRows left right).get (rightRank left right i) = embed 1 (right.get i) := by
  have h : (left.map (embed 0)).length ≤ left.length + i.val := by simp
  change (left.map (embed 0) ++ right.map (embed 1))[left.length+i.val]'(by simp) = _
  rw [List.getElem_append_right h, List.getElem_map]
  simp

theorem erasedProof (q : Checked source) : erase 129 source = some q.raw := by
  refine (congrArg (erase 129) q.actual).trans ?_
  simp [erase,q.leftErased,q.rightErased,Checked.raw]

theorem composeProof (q : Checked source) {env : Env} {k : List Frame} {m mid : Mem.Concrete.State}
    {v : Val} {bs : Bindings} {last : State} {la ra : List SourceRow} {lo ro : List Op}
    (matched : matchPattern q.pat v = some bs)
    (lhs : LocatedPlan file labels id addr q.leftRows la lo
      ⟨.effectExpr q.rawLeft env,.strongBind q.pat q.rawRight env :: k,m⟩ old
      ⟨.value v,.strongBind q.pat q.rawRight env :: k,mid⟩)
    (rhs : LocatedPlan file labels id addr q.rightRows ra ro
      ⟨.effectExpr q.rawRight (extendEnv bs env),k,mid⟩ (finalValue old lo) last) :
    LocatedPlan file labels id addr (parentRows q.leftRows q.rightRows) (parentRows la ra) (lo ++ ro)
      ⟨.effectExpr q.raw env,k,m⟩ old last := by
  have plain (e : EE) (scope : Env) : Interleave.Plain (.effectExpr e scope) :=
    ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  have enter : Local file labels false ⟨.effectExpr q.raw env,k,m⟩ []
      ⟨.effectExpr q.rawLeft env,.strongBind q.pat q.rawRight env :: k,m⟩ :=
    .single (.next (by simp [Checked.raw, requestAux, awaitsScheduling]) (plain _ _))
  have resume : Local file labels false ⟨.value v,.strongBind q.pat q.rawRight env :: k,mid⟩ []
      ⟨.effectExpr q.rawRight (extendEnv bs env),k,mid⟩ :=
    .single (.next (by simp [requestAux, awaitsScheduling, matched]) (plain _ _))
  refine ⟨(lhs.ordered.map (embed 0)).append (rhs.ordered.map (embed 1)),?_,?_⟩
  · simpa only [parentRows,List.map_append,List.map_map,embed,Function.comp_def] using
      congrArg₂ (fun a b => a ++ b) lhs.forms rhs.forms
  · exact .silent lhs.runs.entrySlot enter
      (lhs.runs.append (.silent lhs.runs.endSlot resume rhs.runs))

end Silmaril.Compile.Core.Verified.StrongSequence
