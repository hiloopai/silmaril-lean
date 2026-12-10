module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Replay.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Complete.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Complete.ReaderFrame.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.GuardValue.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Replay.Proofs

open CoreAdapter Continuation ActionCache Producer Generic.GuardJoin.Occurrence
open Core Core.Dynamics Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel n : Nat} (q : Selected p fuel) (a : EndOf q n)

private theorem stores : storeIds tables q.body.spine [] = some (front q) := by
  unfold storeIds front
  induction q.body.spine.stores with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons,ih,Tables.leaf,tables,uid,leaf] at *

theorem inventory (a : EndOf q n) :
    (q.body.rows.map Prod.fst).map leaf =
      front q ++ [guardId q,yesId q,noId q,resultId q] ∧
    (front q ++ [guardId q,yesId q,noId q,resultId q]).Nodup := by
  have eq : (q.body.rows.map Prod.fst).map leaf =
      front q ++ [guardId q,yesId q,noId q,resultId q] := by
    rw [(registered q a).inventory]
    simp [ReaderRows,front,guardId,yesId,noId,resultId,Function.comp_def]
  refine ⟨eq,eq ▸ q.unique.map ?_⟩
  intro x y h
  exact code_injective (Nat.succ.inj h)

theorem exact_replay (b : Bool) (h : Checks q a b) :
    ∃ out, produce q a b = some out ∧
      out.actions = (front q).map (·,true) ++
        [(guardId q,true),(yesId q,b),(noId q,!b),(resultId q,true)] ∧
      out.po = prefixPo (front q) [guardId q,yesId q,noId q,resultId q] ++
        [(noId q,resultId q),(yesId q,resultId q),(guardId q,resultId q),
         (guardId q,noId q),(guardId q,yesId q)] := by
  obtain ⟨cuts,⟨cache,hc⟩,⟨e,he⟩,⟨tr,ht⟩⟩ := h
  obtain ⟨endEval,tree,ids,ha,hr,hi,eq,_,_⟩ := traversal_fold q.body.spine tables
    (entries q a).lookup (condition q b) (n+6) [] e tr he ht
  simp only [List.nil_append] at ha hr
  have body := ReaderFrame.split_eq _ _ a.parsed
  have he' := (congrArg (eval (scope q a b) (n+6) q.body.spine.readerPath) body.symm).trans ha
  have ht' := (congrArg (Order.resolve (scope q a b) (n+6) q.body.spine.readerPath) body.symm).trans hr
  obtain ⟨mask,leaves,po⟩ := ReaderFrame.exact_frame _ _ _ _ _ _ _ _ _ cuts endEval tree he' ht'
  have distinct : ∀ full, eval (scope q a b) (walkFuel q n) [] q.source = some full →
      (full.actions.map Prod.fst).Nodup := by
    intro full hfull
    rw [Option.some.inj (hfull.symm.trans he),eq,Option.some.inj (hi.symm.trans (stores q)),mask]
    simpa [Function.comp_def] using (inventory q a).2
  obtain ⟨out,is,ok,_,his,actions,order⟩ := walkDerivedCache_complete q.body.spine tables (condition q b)
    (enter pinned [] (.run a.ctl.runLabel)).isSome (n+6) (entries q a) cache endEval tree
    (registered q a).registered hc ha hr distinct
  rw [Option.some.inj (his.symm.trans (stores q))] at actions order
  exact ⟨out,ok,by rw [actions,mask],by rw [order,leaves,po]⟩

theorem stable_visits (b b' : Bool) (m : Nat) (path : Path) (body : Body) :
    visits (scope q a b) m path body = visits (scope q a b') m path body := by
  induction m generalizing path body with
  | zero => rfl
  | succ m ih =>
    have same : children (scope q a b) path body = children (scope q a b') path body := by
      obtain ⟨_,node⟩ := body
      cases node <;> rfl
    simp only [visits,same,ih]

theorem writes (b : Bool) {log : Table}
    (hd : derive (scope q a b) (walkFuel q n) [] q.source = some log) :
    ∃ vs, visits (scope q a false) (walkFuel q n) [] q.source = some vs ∧
      log.map Prod.fst = vs.map (fun v => pathCode v.path) ∧ (log.map Prod.fst).Nodup := by
  simp [derive,Option.bind_eq_some_iff] at hd
  obtain ⟨vs,hv,hw,nd⟩ := hd
  refine ⟨vs,(stable_visits q a _ b _ _ _).trans hv,?_,nd⟩
  clear hv nd
  induction vs generalizing log with
  | nil => simp at hw; subst log; rfl
  | cons v vs ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at hw
    obtain ⟨x,y,hx,xs,hxs,rfl⟩ := hw
    simp [write,scope,tables,Tables.scope,uid,Option.bind_eq_some_iff] at hx
    obtain ⟨_,_,rfl,_⟩ := hx
    simp [ih hxs]

theorem at_entry {file : Program} {seed : Mem.Concrete.State} {base : Env}
    (slot : Initializer.SlotRun p.global file seed base) (labels : Labels)
    (h : Checks q a (decision q)) :
    ∃ mid out, MemoryTrace.Run file labels (q.entry base slot.id slot.addr slot.memory)
      (List.replicate q.body.spine.stores.length "Store")
      ⟨.effectExpr q.body.spine.readerRaw (slotEnv p base slot.id slot.addr),q.stack,mid⟩ ∧
      Mem.Concrete.InitializedInt.Holds mid slot.id slot.addr (q.body.spine.last p.global.shape.literal) ∧
      (∃ site, GuardValue.checkedSite q.body.spine.readerPath q.body.spine.reader = some site ∧
        site.val.value (-2147483648) 2147483647 (.specified (q.body.spine.last p.global.shape.literal)) =
          some (decision q)) ∧
      produce q a (decision q) = some out ∧
      let b := decide (q.body.spine.last p.global.shape.literal = q.body.spine.reader.compare)
      out.actions = (front q).map (·,true) ++
        [(guardId q,true),(yesId q,b),(noId q,!b),(resultId q,true)] := by
  obtain ⟨_,mid,steps,slot'⟩ := reached q a slot labels
  obtain ⟨out,ok,mask,_⟩ := exact_replay q a _ h
  refine ⟨mid,out,steps,slot',?_,ok,by simpa only [decision,GuardValue.normalized_eq] using mask⟩
  have cond := h.cuts.condition
  change condition q (decision q) _ _ = _ at cond
  unfold condition at cond
  cases hs : GuardValue.checkedSite q.body.spine.readerPath q.body.spine.reader with
  | none => rw [hs] at cond; contradiction
  | some site =>
    refine ⟨site,rfl,?_⟩
    have valid : GuardBinding.Semantics.Decision.InRange (-2147483648) 2147483647
        (q.body.spine.last p.global.shape.literal) := slot'.bounded
    have lit : GuardBinding.Semantics.Decision.InRange (-2147483648) 2147483647
        q.body.spine.reader.compare := q.body.spine.readerChecked.comparisonFits
    simp [GuardValue.Site.value,site.property,valid,lit,decision]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Replay.Proofs
