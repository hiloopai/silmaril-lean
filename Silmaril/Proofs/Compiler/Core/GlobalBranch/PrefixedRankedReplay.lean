module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Ranked.Replay.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Ranked.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Suffix.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Return.Thms
import Silmaril.Cerberus.Core.MemoryTrace.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Ranked

open Core Core.Dynamics Core.MemoryTrace.IntSlot Guard Bmc.WitnessSmt Bmc.WitnessSmt.RankedReplay
open Silmaril.Compile.Core.Verified.ConvInt
open Silmaril.Compile.Core.Verified.StrongSequence.Ranked (join Row activity)
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {q : Selected p} {s : CheckedSuffix q}
  {file : Program} {seed : Mem.Concrete.State} {base : Env}
  {slot : Initializer.SlotRun p.global file seed base}

-- The embedded positions are ordered even when a static arm is inactive.
theorem activeRowsProof (a : Projection s slot) (tid : Nat) :
    Carrier.rows (a.fixed tid) = [a.leadingRank,a.guardRank,a.armRank,a.resultRank] := by
  cases h : q.taken <;>
    simp [Carrier.rows,Projection.fixed,Silmaril.Compile.Core.Verified.StrongSequence.Ranked.fixed,
      synthesize,withComputedValues,activity,Projection.rows,join,right,left,Row.under,
      List.finRange_succ,Projection.armRank,h] <;> rfl

@[simp] private theorem leadingOp (a : Projection s slot) :
    a.carrier.op a.leadingRank = .write q.value a.prefixFits := rfl

@[simp] private theorem guardOp (a : Projection s slot) : a.carrier.op a.guardRank = .read := rfl

@[simp] private theorem resultOp (a : Projection s slot) : a.carrier.op a.resultRank = .read := rfl

private theorem resultFits (s : CheckedSuffix q) : IsInt q.resultValue := by
  cases h : q.taken
  · simpa [Selected.resultValue,h] using (show IsInt q.suffix.no.literal from s.no.literal ▸ s.noFits)
  · simpa [Selected.resultValue,h] using (show IsInt q.suffix.yes.literal from s.yes.literal ▸ s.yesFits)

private theorem armOp (a : Projection s slot) (fits : IsInt q.resultValue) :
    a.carrier.op a.armRank = .write q.resultValue fits := by
  cases h : q.taken
  · simp only [Projection.armRank,h,Bool.false_eq_true,ite_false]
    have eq : s.no.arm.literal = q.resultValue := by
      simpa [Selected.resultValue,h] using (show s.no.arm.literal = q.suffix.no.literal from s.no.literal)
    exact congrArg (fun z : Subtype IsInt => Op.write z.val z.property)
      (show (⟨s.no.arm.literal,s.noFits⟩ : Subtype IsInt) = ⟨q.resultValue,fits⟩ from Subtype.ext eq)
  · simp only [Projection.armRank,h,ite_true]
    have eq : s.yes.arm.literal = q.resultValue := by
      simpa [Selected.resultValue,h] using (show s.yes.arm.literal = q.suffix.yes.literal from s.yes.literal)
    exact congrArg (fun z : Subtype IsInt => Op.write z.val z.property)
      (show (⟨s.yes.arm.literal,s.yesFits⟩ : Subtype IsInt) = ⟨q.resultValue,fits⟩ from Subtype.ext eq)

theorem rankedLinksProof (a : Projection s slot) (tid : Nat) (labels : Labels)
    (integerRuntime : isConvInt file q.suffix.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.suffix.integerConverter = true) :
    ∃ final, a.Links tid labels final := by
  obtain ⟨final,ls⟩ := s.readerLinks (labels := labels) a.entrySlot integerRuntime loadedRuntime
  obtain ⟨mid,atArm,atReturn,_,armFits,leading,heldMid,guard,heldArm,store,heldWritten,ret,heldFinal⟩ := ls.links
  have guard' : LinkedStep file labels slot.id slot.addr .read q.value
      (q.suffixEntry (slotEnv p base slot.id slot.addr) mid) (s.guard.armEntry base atArm slot.id slot.addr q.value) :=
    (q.suffixEntry_eq base slot.id slot.addr mid).symm ▸ guard
  refine ⟨final,?_⟩
  unfold Projection.Links
  rw [activeRowsProof]
  have store' : LinkedStep file labels slot.id slot.addr (a.carrier.op a.armRank) q.value
      (s.guard.armEntry base atArm slot.id slot.addr q.value)
      (s.guard.afterArm base atReturn slot.id slot.addr q.value) := (armOp a armFits).symm ▸ store
  refine .cons a.entrySlot leading (.cons heldMid guard' (.cons heldArm store' ?_))
  rw [armOp a armFits]
  exact .cons heldWritten ret (.nil heldFinal)

private theorem guardPrefix (a : Projection s slot) (tid : Nat) :
    Carrier.prefix (a.fixed tid) a.guardRank = [a.leadingRank] :=
  Carrier.prefix_eq_of_split (pre := [a.leadingRank]) (post := [a.armRank,a.resultRank]) (activeRowsProof a tid)

private theorem resultPrefix (a : Projection s slot) (tid : Nat) :
    Carrier.prefix (a.fixed tid) a.resultRank = [a.leadingRank,a.guardRank,a.armRank] :=
  Carrier.prefix_eq_of_split (pre := [a.leadingRank,a.guardRank,a.armRank]) (post := []) (activeRowsProof a tid)

theorem rfProof (a : Projection s slot) {tid : Nat} {w : Choices (a.rows.length+1)} (pass : Passes (a.fixed tid) w) :
    w.rf a.guardRank = a.leadingRank ∧ w.rf a.resultRank = a.armRank := by
  have g := (a.serial tid).toLinked.readAt pass [a.leadingRank] [a.armRank,a.resultRank] a.guardRank
    (activeRowsProof a tid) rfl
  have r := (a.serial tid).toLinked.readAt pass [a.leadingRank,a.guardRank,a.armRank] [] a.resultRank
    (activeRowsProof a tid) rfl
  refine ⟨g.1,?_⟩
  rw [r.1]
  simp [Carrier.source,armOp a (resultFits s),kindOf,BaseWitness.Kind.isWrite]

private theorem readsProof (a : Projection s slot) (tid : Nat) :
    (a.serial tid).reads = [(a.guardRank,q.value),(a.resultRank,q.resultValue)] := by
  unfold Linked.reads
  rw [activeRowsProof]
  have filtered : ([a.leadingRank,a.guardRank,a.armRank,a.resultRank] : List (Rank a.rows.length)).filter
      (fun i => (kindOf (a.carrier.op i)).isRead) = [a.guardRank,a.resultRank] := by
    simp only [List.filter_cons,List.filter_nil,leadingOp,guardOp,resultOp,armOp a (resultFits s)]
    rfl
  rw [filtered]
  simp [a.readValue,prefixValue,guardPrefix,resultPrefix,armOp a (resultFits s),finalValue,Op.next]

private theorem finalWrite (a : Projection s slot) (tid : Nat) :
    (a.serial tid).writeValue (a.carrier.source (Carrier.rows (a.fixed tid))) = q.resultValue := by
  rw [a.writeValue,← Carrier.finalValue_eq_payload,activeRowsProof]
  simp [armOp a (resultFits s),finalValue,Op.next]

private theorem labelsEq (a : Projection s slot) (tid : Nat) :
    (a.carrier.ops (a.fixed tid)).map Op.label = ["Store","Load","Store","Load"] := by
  unfold Carrier.ops
  rw [activeRowsProof]
  simp [armOp a (resultFits s),Op.label]

theorem agreementProof (a : Projection s slot) (tid : Nat) (labels : Labels)
    (integerRuntime : isConvInt file q.suffix.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.suffix.integerConverter = true)
    (replay : ∀ m, a.Links tid labels m → RoutedAgreement (a.serial tid).toLinked file labels slot.id slot.addr
      a.entry (returnReady q.resultValue m)) :
    ∃ m, Agreement a tid labels (a.serial tid).toLinked m := by
  obtain ⟨m,links⟩ := rankedLinksProof a tid labels integerRuntime loadedRuntime
  obtain ⟨observed,path,held⟩ := replay m links
  change RoutedReplay file labels slot.id slot.addr a.entry a.carrier.initial (a.carrier.ops (a.fixed tid))
    ((a.serial tid).reads.map Prod.snd) (returnReady q.resultValue m)
    ((a.serial tid).writeValue (a.carrier.source (Carrier.rows (a.fixed tid)))) at observed
  change Mem.Concrete.InitializedInt.Holds m slot.id slot.addr
    ((a.serial tid).writeValue (a.carrier.source (Carrier.rows (a.fixed tid)))) at held
  rw [finalWrite] at observed held
  rw [labelsEq] at path
  exact ⟨m,readsProof a tid,observed,MemoryTrace.Run.trans path (returnTerminal file labels q.resultValue m),held⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Ranked
