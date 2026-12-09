module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Control.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Projection.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Projection.Scoped.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Taint.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Alignment.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Complete.ReaderFrame.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Thms
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Taint.Reader.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Thms
public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Thms
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Continuation.MapWrites.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin

open Core Core.Dynamics CoreAdapter Preexec WitnessSmt RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader
open Producer Continuation ActionCache

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {z : Choices (ids (preexec a l tid)).length}

private theorem armCache {n : Nat} (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source)
    {inp} (origin : Scoped.Origin inp o) (f : ReaderFrame.Frame)
    (shape : q.body.spine.reader.source = f.body) (il ir : Nat)
    (left : ReaderFrame.Local o.scope (n+1) (q.body.spine.readerPath ++ [0,0,1,1,0]) f.yes [il] false)
    (right : ReaderFrame.Local o.scope (n+1) (q.body.spine.readerPath ++ [0,0,1,1,1]) f.no [ir] false)
    (ml : il ∈ o.reader.ids) (mr : ir ∈ o.reader.ids) :
    o.taintScope.ids (q.body.spine.readerPath ++ [0,0,1,1,0]) = some [il] ∧
    o.taintScope.ids (q.body.spine.readerPath ++ [0,0,1,1,1]) = some [ir] := by
  obtain ⟨vs,hvs,lookup⟩ := derived_visits _ _ _ _ _ origin.derivedCache
  obtain ⟨rs,hrs,sub⟩ := q.body.spine.readerVisits o.scope (n+6) [] vs hvs
  simp only [List.nil_append,shape] at hrs
  have ⟨vl,vr⟩ := ReaderFrame.arm_visits o.scope n _ f rs hrs
  obtain ⟨seed,_,pre⟩ := origin.preOrder
  have one (v : Visit) (hm : v ∈ vs) (j : Nat) (x : Eval) (hx : eval o.scope v.fuel v.path v.body = some x)
      (hj : x.actions.map Prod.fst = [j]) (mem : j ∈ o.reader.ids) : o.taintScope.ids v.path = some [j] := by
    obtain ⟨key,_,hw,_,_⟩ := lookup v hm
    have role := MapWrites.first_binding 0 seed o.tree origin.distinct j (o.readerIds ▸ mem)
    have res := Taint.ids_of_visit o.taintScope _ [] _ vs o.cache v x key hvs origin.derivedCache hm hw rfl hx (by
      intro i mem
      simp only [hj,List.mem_singleton] at mem
      subst i
      exact ⟨⟨j,0⟩,by simpa [Scoped.Result.taintScope,pre] using role,rfl⟩)
    simpa only [hj] using res
  exact ⟨one _ (sub vl) il _ left.actions (by simp) ml,
    one _ (sub vr) ir _ right.actions (by simp) mr⟩

theorem ctrlAlignmentProof (g : Checked a l tid) (u : Inputs) (unique : UniqueUIDs a u) (n : Nat)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source)
    (h : run g z u _ = some o) (cut : Cut a o.scope n) (tc : CtrlCut a u n o) :
    o.raw.deps.ctrl = (source a l tid).deps.ctrl ∧ o.projected.deps.ctrl = (preexec a l tid).ctrl := by
  obtain ⟨cond,origin⟩ := run_origin g u _ o h
  obtain ⟨inl,sco⟩ := origin.registered
  obtain ⟨f,i,j,k,m,hf,hi,hj,hk,hm,frame⟩ := cut
  obtain ⟨f',hf',⟨tc⟩⟩ := tc
  have eq := Option.some.inj (hf'.symm.trans hf)
  subst f'
  have ye := leaf_lookup a u unique inl cond a.yesRank _ a.readerPaths.2.1
  have no := leaf_lookup a u unique inl cond a.noRank _ a.readerPaths.2.2.1
  rw [← sco] at ye no
  have jeq := Option.some.inj (hj.symm.trans ye)
  have keq := Option.some.inj (hk.symm.trans no)
  subst j; subst k
  have orderCut : Cut a o.scope n := ⟨f,i,_,_,m,hf,hi,hj,hk,hm,frame⟩
  have inIds (r : Rank a.rows.length) (hr : r ∈ [a.guardRank,a.yesRank,a.noRank,a.resultRank]) : rankId r ∈ o.reader.ids := by
    rw [Output.ids,(run_alignment g u unique n o h orderCut).1]
    unfold inventory
    rw [a.staticRanks]
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨r,List.mem_append_right _ hr,rfl⟩,rfl⟩
  have inY := inIds a.yesRank (by simp)
  have inN := inIds a.noRank (by simp)
  have shape := ReaderFrame.split_eq _ _ hf
  obtain ⟨il,ir⟩ := armCache o origin f shape _ _ frame.yes frame.no inY inN
  have all := origin.taintReplay
  change Taint.walkWith o.taintScope u.pureExpand _ [] (Taint.globals [p.global.name]) q.source = some o.taint at all
  obtain ⟨tail,ht,_,_,ctrl⟩ := taint_fold q.body.spine o.taintScope u.pureExpand (n+6) [] _ o.taint all
  simp only [List.nil_append,shape] at ht
  have taint := ctrl.trans (ReaderFrame.taint_frame o.taintScope u.pureExpand n _ _ f _ _ _ tc il ir tail ht)
  obtain ⟨i₀,j₀,hi₀,hj₀,_,_,raw⟩ := origin.rawInput
  have rawCtrl : o.raw.deps.ctrl = [(guardId a,noId a),(guardId a,yesId a)] := by
    simpa only [raw,readerInput] using taint
  have sourceCtrl : (source a l tid).deps.ctrl = [(guardId a,noId a),(guardId a,yesId a)] := by
    rfl
  obtain ⟨_,_,po,_⟩ := projected_alignment g u unique n o h orderCut
  obtain ⟨_,_,final⟩ := origin.finalRoles hi₀ hj₀
  have bg := final _ (inIds a.guardRank (by simp))
  have bl := final _ inY
  have br := final _ inN
  obtain ⟨_,_,_,cs,_,_,_,hc,_,_,_,_,out⟩ :=
    (ActionMap.project_eq_some_iff _ _ _ _ _ _ _).mp o.projectedBy
  rw [rawCtrl] at hc
  simp only [ActionMap.resolve,List.mapM_cons,List.mapM_nil,bg,bl,br,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def] at hc
  cases Option.some.inj hc
  exact ⟨rawCtrl.trans sourceCtrl.symm,by
    rw [out,po]
    simp only [ActionMap.ids,List.map_cons,List.map_nil]
    change _ = (source a l tid).deps.ctrl.filter (preexec a l tid).po.contains
    rw [sourceCtrl]⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin
