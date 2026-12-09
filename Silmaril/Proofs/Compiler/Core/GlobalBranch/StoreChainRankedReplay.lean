module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Replay.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Execution.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Suffix.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Return.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Routed.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Thms
import Silmaril.Cerberus.Core.MemoryTrace.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Ranked.Projection

open Core Core.Dynamics Core.MemoryTrace Core.MemoryTrace.IntSlot Guard Bmc.WitnessSmt Bmc.WitnessSmt.RankedReplay
open Silmaril.Compile.Core.Verified.ConvInt
open Silmaril.Compile.Core.Verified.StrongSequence (embed)
open Silmaril.Compile.Core.Verified.StrongSequence.Ranked (Row)
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {file : Program} {labels : Labels} {seed : Mem.Concrete.State} {base : Env}
  {fuel : Nat} {q : Selected p fuel} {slot : Initializer.SlotRun p.global file seed base}
  {loc : Loc} {marker : Option Nat} {ci : Sym} {src : Body} {raw : EE} {budget : Nat} {rows : List SourceRow}
  {id addr : Int}

/-- Consume the rank enumeration and checked store inventory together. Each
head link starts at the parent's binder and ends at its actual right child. -/
private theorem tagStores {n : Nat} (carrier : Carrier n) (c : Spine p loc marker ci src raw budget rows)
    (env : Env) (k : List Frame) (lookup : env.lookup p.global.name = some (.object (.pointer (.allocated id addr))))
    (path : Rank n → CoreAdapter.Path) (root : CoreAdapter.Path)
    {tags rest : List (Rank n)} (paths : tags.map path = (prefixRows c).map (fun r => root ++ r.site.1))
    (ops : tags.map carrier.op = (prefixRows c).map Row.op)
    {m : Mem.Concrete.State} {old : Int} (init : Mem.Concrete.InitializedInt.Holds m id addr old)
    (finish : Mem.Concrete.State → State)
    (tail : ∀ mid, Mem.Concrete.InitializedInt.Holds mid id addr (c.last old) →
      ∃ final, RoutedSegmentPlan carrier file labels id addr ⟨.effectExpr c.readerRaw env,k,mid⟩
        (c.last old) rest (finish final)) :
    ∃ final, RoutedSegmentPlan carrier file labels id addr ⟨.effectExpr raw env,k,m⟩ old (tags ++ rest) (finish final) := by
  induction c generalizing root tags m old with
  | ending _ =>
    cases tags with
    | nil => exact tail m init
    | cons tag more => simp [prefixRows] at paths
  | @store lhs rhs rawL rawR budget rows ann pat value discard operand erased _ _ _ _ _ c ih =>
    cases tags with
    | nil => simp [prefixRows] at ops
    | cons tag more =>
      have sites : path tag = root ++ [0,0] ∧
          more.map path = (prefixRows c).map (fun r => (root ++ [1]) ++ r.site.1) := by
        simpa [prefixRows,Row.under,embed,List.map_map,Function.comp_def,List.append_assoc] using paths
      have pairs : carrier.op tag = .write value (storeFits operand erased) ∧
          more.map carrier.op = (prefixRows c).map Row.op := by
        simpa [prefixRows,Row.under,List.map_map,Function.comp_def] using ops
      obtain ⟨mid,fits,step,held⟩ := Chain.storeBinder (p := p) (file := file) (labels := labels)
        (rawR := rawR) (k := k) ann discard operand erased lookup init
      obtain ⟨final,next⟩ := ih (root ++ [1]) sites.2 pairs.2 held tail
      have headOp : carrier.op tag = .write value fits := pairs.1
      have linked : LinkedStep file labels id addr (carrier.op tag) old
          ⟨.effectExpr (.mk ann (.sseq pat rawL rawR)) env,k,m⟩ ⟨.effectExpr rawR env,k,mid⟩ := headOp.symm ▸ step
      refine ⟨final,.cons init linked ?_⟩
      rwa [headOp]

theorem rankedLinksProof (a : Projection q slot) (tid : Nat) (labels : Labels)
    (integerRuntime : isConvInt file q.body.spine.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.body.spine.reader.integerConverter = true) :
    ∃ final, a.Links tid labels final := by
  let env := slotEnv p base slot.id slot.addr
  have lookup : env.lookup p.global.name = some (.object (.pointer (.allocated slot.id slot.addr))) := by
    simp [env,slotEnv,extendEnv]
  unfold Links
  rw [a.activeRows tid]
  refine tagStores a.carrier q.body.spine env q.stack lookup (fun r => (a.path r).2) []
    a.prefixPaths a.prefixOps a.entrySlot a.readback ?_
  intro mid held
  obtain ⟨final,ls⟩ := q.body.spine.readerChecked.terminalLinks (file := file) (labels := labels) (base := base)
    held integerRuntime loadedRuntime
  obtain ⟨atArm,atReturn,fits,load,heldArm,store,heldReturn,readBack,heldFinal⟩ := ls.links
  have load' := (q.readerEntry_eq base slot.id slot.addr mid).symm ▸ load
  have storeOp : a.carrier.op a.armRank = .write (q.body.spine.result a.initValue) fits := a.armOp
  refine ⟨final,.cons held (a.guardOp.symm ▸ load') ?_⟩
  rw [a.guardOp]
  refine .cons heldArm (storeOp.symm ▸ store) ?_
  rw [storeOp]
  exact .cons heldReturn (a.resultOp.symm ▸ readBack) (by rw [a.resultOp]; exact .nil heldFinal)

private theorem readRanks (a : Projection q slot) (tid : Nat) :
    (Carrier.rows (a.fixed tid)).filter (fun i => (kindOf (a.carrier.op i)).isRead) = [a.guardRank,a.resultRank] := by
  have none : a.prefixRanks.filter (fun i => (kindOf (a.carrier.op i)).isRead) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    have w := a.prefixWrite r hr
    cases h : a.carrier.op r with
    | read => simp [h,kindOf,BaseWitness.Kind.isWrite] at w
    | write => simp [kindOf,BaseWitness.Kind.isRead]
  rw [a.activeRows,List.filter_append,none]
  simp [a.guardOp,a.armOp,a.resultOp,kindOf,BaseWitness.Kind.isRead]

private theorem reads (a : Projection q slot) (tid : Nat) :
    (a.serial tid).reads = [(a.guardRank,q.body.spine.last a.initValue),(a.resultRank,q.body.spine.result a.initValue)] := by
  unfold Linked.reads
  rw [readRanks]
  simp [a.readValue,(a.readValues tid).1,(a.readValues tid).2]

private theorem latestValue (a : Projection q slot) (tid : Nat) :
    (a.serial tid).writeValue (a.carrier.source (Carrier.rows (a.fixed tid))) = q.body.spine.result a.initValue := by
  rw [a.writeValue,← Carrier.finalValue_eq_payload]
  exact a.finalSlotValue tid

theorem agreementProof (a : Projection q slot) (tid : Nat) (labels : Labels)
    {w : Choices (a.rows.length+1)} (pass : Passes (a.fixed tid) w)
    (integerRuntime : isConvInt file q.body.spine.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.body.spine.reader.integerConverter = true) :
    ∃ final, a.Agreement tid labels w final := by
  obtain ⟨final,ls⟩ := rankedLinksProof a tid labels integerRuntime loadedRuntime
  have replay := (a.serial tid).toLinked.routedAgreement pass ls
  obtain ⟨run,steps,held⟩ := replay
  change Run file labels a.entry ((a.carrier.ops (a.fixed tid)).map Op.label) (a.readback final) at steps
  rw [latestValue a tid] at run held
  rw [a.labels tid] at steps
  refine ⟨final,ls,(a.readSources pass).1,(a.readSources pass).2,reads a tid,run,?_,held⟩
  simpa only [List.append_nil] using steps.trans (returnTerminal file labels (q.body.spine.result a.initValue) final)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Ranked.Projection
