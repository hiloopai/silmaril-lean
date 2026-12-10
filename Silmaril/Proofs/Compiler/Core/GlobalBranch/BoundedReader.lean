module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Depth.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Execution.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Complete.ReaderFrame.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence.Thms
import Silmaril.Cerberus.Core.MemoryTrace.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Proofs

open Core Core.Dynamics CoreAdapter Continuation BodyRead.Wrapper
open Producer Generic.GuardJoin.Occurrence
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel n : Nat}

private def ret (c : BodyRead.Wrapper.Control) (x : Body) : Body :=
  .mk c.ann.epilogueSeq (.sseq (discard c.ann.epilogueDiscard)
    (.mk c.ann.resultSeq (.sseq c.resultPattern (.mk c.ann.bound (.bound x))
      (c.transfer .ctype (.loaded .integer)))) (c.epilogue .unit))

private theorem flatten {b : Body} (a : Terminal b n) :
    b = .mk a.frame.wrapAnn (.sseq a.frame.wrapPat
      (.mk a.frame.startAnn (.sseq a.frame.startPat (branch a.frame) (ret a.ctl a.inner)))
      (a.ctl.save (.loaded .integer))) := by
  have eq := (splitBody_iff _ _ _).mp a.wrapper
  unfold BodyRead.Wrapper.Control.typedBody BodyRead.Wrapper.Control.body at eq
  injection eq with _ en
  injection en with _ er es
  exact (ReaderFrame.split_eq _ _ a.parsed).trans (by
    unfold ReaderFrame.Frame.body
    rw [er, es]
    rfl)

private theorem terminalLabel {b : Body} (a : Terminal b n) (k : Nat) :
    Inline.findLabel a.ctl.runLabel (n+6+k) b =
      some (some ([a.ctl.saved], a.ctl.savedBody (.loaded .integer : BaseType))) := by
  have hm := plain_miss a.prelude (m := n+k+4) (by omega) a.ctl.runLabel
  conv => lhs; arg 3; rw [flatten a]
  rw [show n+6+k = n+k+4+2 by omega]
  simp [Inline.findLabel, hm, ret, BodyRead.Wrapper.Control.save, BodyRead.Wrapper.Control.epilogue,
    BodyRead.Wrapper.Control.transfer, a.label]

private theorem rawLabel {b : Body} {r : EE} (a : Terminal b n) (h : erase 128 b = some r) :
    saves r = [(a.ctl.saveLabel,[a.ctl.saved],a.ctl.savedBody ())] := by
  rw [flatten a] at h
  have save : erase 127 (a.ctl.save (.loaded .integer : BaseType)) = some (a.ctl.save ()) := rfl
  have transfer : erase 124 (a.ctl.transfer .ctype (.loaded .integer) : Body) =
      some (a.ctl.transfer () ()) := rfl
  have epi : erase 125 (a.ctl.epilogue .unit : Body) = some (a.ctl.epilogue ()) := rfl
  simp [ret, save, transfer, epi, erase, Option.bind_eq_some_iff] at h
  obtain ⟨_,hb,_,_,rfl⟩ := h
  simp [saves, plain_erased a.prelude hb, BodyRead.Wrapper.Control.save, BodyRead.Wrapper.Control.transfer,
    BodyRead.Wrapper.Control.epilogue, BodyRead.Wrapper.Control.savedBody]

private theorem prefixLabels {loc marker ci source raw budget rows}
    (c : Spine p loc marker ci source raw budget rows) (label : Sym) :
    Inline.findLabel label (n+6+c.stores.length) source =
      Inline.findLabel label (n+6) c.reader.source ∧ saves raw = saves c.readerErased.body := by
  induction c with
  | ending e => exact ⟨by simp [Spine.reader, Spine.stores, e.source_eq],rfl⟩
  | @store lhs _ _ _ _ _ _ _ _ _ checked _ _ _ noLabels _ _ tail ih =>
    have left : plain 2 lhs = true := by
      unfold storeValue at checked
      split at checked
      · rfl
      · contradiction
    have hm := plain_miss left (m := n+6+tail.stores.length) (by omega) label
    simp [Spine.reader,Spine.stores,Spine.readerErased,Inline.findLabel,hm,ih.1,saves,noLabels,ih.2]

private theorem test_enter (d : Nat) (s : Stack) (a : Site) :
    (enter d s a).isSome = decide (s.count a.name < a.limit d) := by
  unfold enter
  split <;> simp_all

theorem register_iff (q : Selected p fuel) (a : EndOf q n) (d : Nat) (s : Stack) :
    register q a d s = some (entries q a) ↔ s.count (key (.sym a.ctl.runLabel)) < d := by
  have reg := reader_registered q.body.spine.readerPath (n+1+q.body.spine.stores.length)
    a.ctl a.frame.wrapAnn a.frame.startAnn a.frame.wrapPat a.frame.startPat
    (branch a.frame) a.frame.ret a.frame.save a.inner a.wrapper
    (plain_miss a.prelude (by omega) _) a.label a.formal
  rw [show n+1+q.body.spine.stores.length+5 = walkFuel q n by unfold walkFuel; omega] at reg
  have body := ReaderFrame.split_eq _ _ a.parsed
  unfold register
  conv => lhs; lhs; arg 5; rw [body]
  have test : (enter d s (.run a.ctl.runLabel)).isSome =
      decide (s.count (key (.sym a.ctl.runLabel)) < d) := by
    exact test_enter d s (.run a.ctl.runLabel)
  rw [test]
  by_cases lt : s.count (key (.sym a.ctl.runLabel)) < d
  · rw [decide_eq_true lt]
    exact iff_of_true reg lt
  · rw [decide_eq_false lt]
    exact iff_of_false (by intro h; cases h) lt

theorem registered (q : Selected p fuel) (a : EndOf q n) : Registered q a := by
  obtain ⟨ht,hr⟩ := prefixLabels (n := n) q.body.spine a.ctl.runLabel
  have raw := hr.trans (rawLabel a q.body.spine.readerErased.erased)
  refine ⟨ht.trans (terminalLabel a 0), raw, ?_, (register_iff q a _ _).mpr (by simp [pinned]),
    q.body.spine.typedScan,q.body.spine.erasedScan,q.body.spine.inventory⟩
  intro fallback v env
  unfold Selected.stack
  rw [raw]
  have lookup : (Map.ofList [(a.ctl.saveLabel,[a.ctl.saved],a.ctl.savedBody ())] : Labels).lookup
      a.ctl.runLabel = some ([a.ctl.saved],a.ctl.savedBody ()) := by
    change Finmap.lookup (MapKey.key a.ctl.runLabel)
      ((∅ : Labels).insert a.ctl.saveLabel ([a.ctl.saved],a.ctl.savedBody ())) = _
    rw [show MapKey.key a.ctl.runLabel = MapKey.key a.ctl.saveLabel from a.label.symm]
    exact Map.lookup_insert _ _ _
  simp only [jumpDestination,procedureContext,List.reverse_singleton,lookup]
  rfl

theorem reached (q : Selected p fuel) (a : EndOf q n)
    {file : Program} {seed : Mem.Concrete.State} {base : Env}
    (slot : Initializer.SlotRun p.global file seed base) (labels : Labels) :
    Registered q a ∧ ∃ mid, MemoryTrace.Run file labels (q.entry base slot.id slot.addr slot.memory)
      (List.replicate q.body.spine.stores.length "Store")
      ⟨.effectExpr q.body.spine.readerRaw (slotEnv p base slot.id slot.addr),q.stack,mid⟩ ∧
      Mem.Concrete.InitializedInt.Holds mid slot.id slot.addr (q.body.spine.last p.global.shape.literal) := by
  obtain ⟨mid,steps,held⟩ := q.body.spine.executeStores (file := file) (labels := labels)
    (slotEnv p base slot.id slot.addr) q.stack (by simp [slotEnv,extendEnv]) slot.initialized
  exact ⟨registered q a,mid,steps.sound,held⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Proofs
