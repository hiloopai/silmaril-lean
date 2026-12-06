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

private theorem effectPlain (e : EE) (env : Env) : Interleave.Plain (.effectExpr e env) :=
  ⟨(fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩

theorem enterProof {env : Env} {k : List Frame} {m : Mem.Concrete.State}
    (ann : List Annot) (pat : Pattern Sym) (l r : EE) :
    Local file labels false ⟨.effectExpr (.mk ann (.sseq pat l r)) env,k,m⟩ []
      ⟨.effectExpr l env,.strongBind pat r env :: k,m⟩ :=
  .single (.next (by simp [requestAux,awaitsScheduling]) (effectPlain _ _))

theorem resumeProof {env : Env} {k : List Frame} {m : Mem.Concrete.State} {v : Val}
    {pat : Pattern Sym} {r : EE} {bs : Bindings} (matched : matchPattern pat v = some bs) :
    Local file labels false ⟨.value v,.strongBind pat r env :: k,m⟩ []
      ⟨.effectExpr r (extendEnv bs env),k,m⟩ :=
  .single (.next (by simp [requestAux,awaitsScheduling,matched]) (effectPlain _ _))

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
  refine ⟨(lhs.ordered.map (embed 0)).append (rhs.ordered.map (embed 1)),?_,?_⟩
  · simpa only [parentRows,List.map_append,List.map_map,embed,Function.comp_def] using
      congrArg₂ (fun a b => a ++ b) lhs.forms rhs.forms
  · exact .silent lhs.runs.entrySlot (enterProof q.ann q.pat q.rawLeft q.rawRight)
      (lhs.runs.append (.silent lhs.runs.endSlot (resumeProof matched) rhs.runs))

end Silmaril.Compile.Core.Verified.StrongSequence
