module

public import Silmaril.Proofs.Machine.BNIL.VeIRRuntimeLoopCode
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeLoopCode
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeNormalize
import all Silmaril.Proofs.Machine.BNIL.VeIRBuilder
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeRegionCode
import all Silmaril.Proofs.Machine.BNIL.VeIRRuntimeTrace

@[expose] public section

namespace Silmaril.Proofs.Machine.BNIL.VeIRSound

open Silmaril.Machine.BNIL VeIRCore

structure EventDraft where
  countName : String
  testName : String
  limit : Ref
  preamble : TracePreambleCode
  one : Ref
  two : Ref
  ptr0 : String
  index1 : String
  ptr1 : String
  index2 : String
  ptr2 : String
  nextCount : String

def EventDraft.writes (c : EventDraft) : List String :=
  [c.ptr0, c.index1, c.ptr1, c.index2, c.ptr2, c.nextCount]

def EventDraft.guard (c : EventDraft) : VeIRCore.Block :=
  ⟨"event", [], #[.bind c.countName (.load .i64 (VeIR.ptrRef s!"%slot{VeIR.traceCountSlot}")),
      .bind c.testName (.icmp .ult w64 (VeIR.intRef c.countName) c.limit)],
    .condBr (VeIR.intRef c.testName w1) ⟨"writeTrace", []⟩ ⟨"trap", []⟩⟩

def EventDraft.base (c : EventDraft) : Ref := VeIR.intRef (c.preamble.names 7)
def EventDraft.header (c : EventDraft) : Ref := VeIR.intRef (c.preamble.names 6)
def EventDraft.payload (c : EventDraft) : Ref := VeIR.intRef (c.preamble.names 1)

def EventDraft.write (c : EventDraft) : VeIRCore.Block :=
  ⟨"writeTrace", [], c.preamble.body ++ #[
    .bind c.ptr0 (.gepDyn .i64 (VeIR.ptrRef "%trace") c.base),
    .store .i64 c.header (VeIR.ptrRef c.ptr0),
    .bind c.index1 (.binop .add w64 c.base c.one),
    .bind c.ptr1 (.gepDyn .i64 (VeIR.ptrRef "%trace") (VeIR.intRef c.index1)),
    .store .i64 addrRef (VeIR.ptrRef c.ptr1),
    .bind c.index2 (.binop .add w64 c.base c.two),
    .bind c.ptr2 (.gepDyn .i64 (VeIR.ptrRef "%trace") (VeIR.intRef c.index2)),
    .store .i64 c.payload (VeIR.ptrRef c.ptr2),
    .bind c.nextCount (.binop .add w64 c.preamble.count c.one),
    .store .i64 (VeIR.intRef c.nextCount) (VeIR.ptrRef s!"%slot{VeIR.traceCountSlot}")], .br ⟨"dispatch", []⟩⟩

set_option maxHeartbeats 1200000 in
def EventDraft.suffix (c : EventDraft) : TraceSuffixCode c.write 9 :=
  ⟨c.preamble.count, c.base, c.header, addrRef, c.payload, c.one, c.two,
    c.ptr0, c.ptr1, c.ptr2, c.index1, c.index2, c.nextCount, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

structure EmittedEvent (capacity : Nat) (before after : VeIR.Output) where
  draft : EventDraft
  blocks : after.blocks = (before.blocks.push (runtimeDraft draft.guard)).push (runtimeDraft draft.write)
  count : draft.preamble.count = VeIR.intRef draft.countName
  guardNames : RuntimeTemp draft.countName ∧ RuntimeTemp draft.testName
  prefixNames : ∀ j, RuntimeTemp (draft.preamble.names j)
  suffixNames : ∀ n ∈ draft.writes, RuntimeTemp n
  limit : after.constants[(64, capacity.toUInt64)]? = some draft.limit
  zero : after.constants[(64, (0 : UInt64))]? = some draft.preamble.zero
  eight : after.constants[(64, (8 : UInt64))]? = some draft.preamble.eight
  nine : after.constants[(64, (9 : UInt64))]? = some draft.preamble.nine
  three : after.constants[(64, (3 : UInt64))]? = some draft.preamble.three
  one : after.constants[(64, (1 : UInt64))]? = some draft.one
  two : after.constants[(64, (2 : UInt64))]? = some draft.two
  resumes : after.resumes = before.resumes

private theorem reservedRead (s : VeIR.Output) (slot : Nat) (below : slot < s.firstLocalSlot)
    (uncached : s.localValues[slot]? = none) :
    (VeIR.readLocal slot).run s = (do
      let ref ← VeIR.load (VeIR.ptrRef s!"%slot{slot}")
      modify fun (t : VeIR.Output) => {t with localValues := t.localValues.insert slot ref}
      pure ref).run s := by
  unfold VeIR.readLocal
  simp only [StateT.run_bind, StateT.run_get, pure_bind, uncached, ge_iff_le, Nat.not_le_of_lt below, ite_false]

private theorem reservedWrite (s : VeIR.Output) (slot : Nat) (r : Ref) (below : slot < s.firstLocalSlot) :
    (VeIR.writeLocal slot r).run s = (do
      VeIR.store r (VeIR.ptrRef s!"%slot{slot}")
      modify fun (t : VeIR.Output) => {t with localValues := t.localValues.insert slot r}).run s := by
  unfold VeIR.writeLocal
  simp only [StateT.run_bind, memoryStore, runtime_ok_bind, StateT.run_get, ge_iff_le, Nat.not_le_of_lt below, ite_false, pure_bind]

private theorem modifyRun (s : VeIR.Output) (f : VeIR.Output → VeIR.Output) :
    (modify f : VeIR.Emit Unit).run s = .ok ((), f s) := rfl

private theorem traceFields (header payload index : Ref) :
    (forIn ([header, VeIR.intRef "%address", payload].zipIdx) () (fun x _ =>
      if (x.2 == 0) = true then do
        let idx ← pure index
        let ptr ← VeIR.inst (.gepDyn .i64 (VeIR.ptrRef "%trace") idx)
        VeIR.store x.1 ptr
        return .yield ()
      else do
        let offset ← VeIR.lit x.2
        let idx ← VeIR.bin .add index offset
        let ptr ← VeIR.inst (.gepDyn .i64 (VeIR.ptrRef "%trace") idx)
        VeIR.store x.1 ptr
        return .yield ()) : VeIR.Emit Unit) = (do
      VeIR.store header (← VeIR.gepDyn (VeIR.ptrRef "%trace") .i64 index)
      let addrIndex ← VeIR.bin .add index (← VeIR.lit 1)
      VeIR.store (VeIR.intRef "%address") (← VeIR.gepDyn (VeIR.ptrRef "%trace") .i64 addrIndex)
      let valueIndex ← VeIR.bin .add index (← VeIR.lit 2)
      VeIR.store payload (← VeIR.gepDyn (VeIR.ptrRef "%trace") .i64 valueIndex)) := by
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil,
    pure_bind, Nat.reduceAdd]
  simp [bind_assoc, VeIR.gepDyn]

attribute [local irreducible] RuntimeLiteralPool.allocate

set_option maxHeartbeats 14000000 in
/-- Recover the capacity guard and the exact trace payload stores. -/
theorem veir_emitEvent_emitted (capacity : Nat) (s t : VeIR.Output)
    (reserved : VeIR.memoryResultSlot < s.firstLocalSlot)
    (run : (VeIR.emitEvent capacity).run s = .ok ((), t)) : Nonempty (EmittedEvent capacity s t) := by
  have countSlot : VeIR.traceCountSlot < s.firstLocalSlot := Nat.lt_trans (by decide) reserved
  have invocSlot : VeIR.invocationSlot < s.firstLocalSlot := Nat.lt_trans (by decide) reserved
  unfold VeIR.emitEvent VeIR.isNonzero at run
  simp (config := {maxSteps := 1000000}) (disch := (first | assumption | (simp [RuntimeLiteralPool.allocate_cache, bits64, Std.HashMap.getElem?_insert,
    VeIR.traceCountSlot, VeIR.invocationSlot, VeIR.memoryResultSlot] <;> done) | decide)) only
    [traceFields, bind_assoc, StateT.run_bind, runtime_ok_bind, runtimeBegin_run, runtimeTerminate_run, modifyRun,
      runtimeLit_run, runtimeBin64_run, runtimeCmp64_run, memorySelect64, memoryStore,
      reservedRead, reservedWrite, RuntimeLiteralPool.allocate_known,
      veir_inst, VeIR.gepDyn, VeIR.load, VeIR.branch, VeIR.condBranch, Op.resultType,
      runtimeLiteral, RuntimeLiteralPool.output, Array.size_push, Array.size_modify,
      runtimeModify_last, modify_pushed, StateT.run_pure, runtime_except_pure,
      RuntimeLiteralPool.allocate_cache, bits64,
      Prod.mk.injEq, ite_true, Nat.add_assoc] at run
  cases Except.ok.inj run
  clear run
  let pl := ({RuntimeLiteralPool.output s with nextName := s.nextName + 1}).allocate w64 capacity.toUInt64
  let p0 := ({pl.2 with nextName := pl.2.nextName + 1}).allocate w64 0
  let p9 := ({p0.2 with nextName := p0.2.nextName + 3}).allocate w64 9
  let p8 := ({p9.2 with nextName := p9.2.nextName + 1}).allocate w64 8
  let p3 := ({p8.2 with nextName := p8.2.nextName + 3}).allocate w64 3
  let p1 := ({p3.2 with nextName := p3.2.nextName + 2}).allocate w64 1
  let p2 := ({p1.2 with nextName := p1.2.nextName + 2}).allocate w64 2
  let preamble : TracePreambleCode := ⟨fun j =>
      (#[s!"%v{p0.2.nextName}", s!"%v{p0.2.nextName + 1}", s!"%v{p0.2.nextName + 2}",
        s!"%v{p9.2.nextName}", s!"%v{p8.2.nextName}", s!"%v{p8.2.nextName + 1}",
        s!"%v{p8.2.nextName + 2}", s!"%v{p3.2.nextName}"] : Array String)[j.val],
    VeIR.intRef s!"%v{s.nextName}", p0.1, p8.1, p9.1, p3.1⟩
  let draft : EventDraft := ⟨s!"%v{s.nextName}", s!"%v{pl.2.nextName}", pl.1, preamble, p1.1, p2.1,
    s!"%v{p3.2.nextName + 1}", s!"%v{p1.2.nextName}", s!"%v{p1.2.nextName + 1}",
    s!"%v{p2.2.nextName}", s!"%v{p2.2.nextName + 1}", s!"%v{p2.2.nextName + 2}"⟩
  refine ⟨⟨draft, ?_, rfl, ⟨generated_value _, generated_value _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩⟩
  · rfl
  · intro j
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => exact generated_value _
  · intro n h
    simp only [EventDraft.writes, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact generated_value _
  all_goals
    repeat' first
      | with_reducible apply RuntimeLiteralPool.allocated_here
      | apply RuntimeLiteralPool.allocated_here
      | with_reducible apply RuntimeLiteralPool.allocate_keeps
      | apply RuntimeLiteralPool.allocate_keeps

private theorem runtimeInputTemp {n : String} (temp : RuntimeTemp n) {ref : Ref}
    (input : ref ∈ [addrRef, widthRef, VeIR.intRef "%op", VeIR.intRef "%data", VeIR.intRef "%accum"]) : n ≠ ref.name := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at input
  rcases input with rfl | rfl | rfl | rfl | rfl <;> exact temp.neSecond (by decide)

set_option maxHeartbeats 1800000 in
/-- Lift the guard and successful write into the module, using global SSA
    uniqueness for separation of the guard, prefix and suffix definitions. -/
theorem veir_event_certificates {setup s t : VeIR.Output} {cap : Nat} {m : VeIRModule} {blocks : Blocks}
    {trap dispatch : VeIRCore.Block} (emitted : EmittedEvent cap s t)
    (map : buildBlockMap m.blocks = .ok blocks) (global : (m.blocks.toList.flatMap VeIRCore.Block.definitions).Nodup)
    (retains : ∀ b, runtimeDraft b ∈ t.blocks → blocks[b.label]? = some b)
    (declared : ConstantsDeclared setup) (forms : RuntimeConstantForms setup)
    (cache : ∀ (key : Nat × UInt64) (ref : Ref), t.constants[key]? = some ref → setup.constants[key]? = some ref)
    (trapAt : blocks["trap"]? = some trap) (trapArgs : trap.args = [])
    (dispatchAt : blocks["dispatch"]? = some dispatch) (dispatchArgs : dispatch.args = []) :
    ∃ code : RuntimeEventCode setup cap blocks emitted.draft.write trap dispatch,
      blocks["event"]? = some code.event ∧
      ("%resume" ≠ code.testName ∧ "%resume" ≠ code.countName) ∧
      (∀ j, code.preamble.names j ≠ "%resume") ∧ "%resume" ∉ code.suffix.writes := by
  let c := emitted.draft
  let pre := (List.finRange 8).map c.preamble.names
  have hguard : blocks["event"]? = some c.guard := retains c.guard (by rw [emitted.blocks]; simp [c])
  have hwrite : blocks["writeTrace"]? = some c.write := retains c.write (by rw [emitted.blocks]; simp [c])
  have defs : ([c.guard, c.write].flatMap VeIRCore.Block.definitions) = [c.countName, c.testName] ++ (pre ++ c.writes) := rfl
  have unique : ([c.countName, c.testName] ++ (pre ++ c.writes)).Nodup := by
    rw [← defs]
    apply selectedRuntimeDefs_nodup map global
    · change ["event", "writeTrace"].Nodup; decide
    · intro b h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> assumption
  have split1 := List.nodup_append.mp unique
  have split2 := List.nodup_append.mp split1.2.1
  have preMem (j : Fin 8) : c.preamble.names j ∈ pre := List.mem_map_of_mem (by simp)
  have noGuard {name : String} (h : name ∈ pre ++ c.writes) : name ≠ c.countName ∧ name ≠ c.testName :=
    ⟨fun eq => split1.2.2 _ (by simp) _ h eq.symm, fun eq => split1.2.2 _ (by simp) _ h eq.symm⟩
  have noSuffix (j : Fin 8) : c.preamble.names j ∉ c.writes := fun h => split2.2.2 _ (preMem j) _ h rfl
  have distinct : Function.Injective c.preamble.names := by
    intro a b eq
    apply Fin.ext
    apply split2.1.eq_of_getElem_eq (i := a.val) (j := b.val) (by simp [pre]) (by simp [pre])
    simp only [pre, List.getElem_map, List.getElem_finRange]
    exact eq
  have limit := constantOperand setup declared (cache _ _ emitted.limit)
  have zero := constantOperand setup declared (cache _ _ emitted.zero)
  have eight := constantOperand setup declared (cache _ _ emitted.eight)
  have nine := constantOperand setup declared (cache _ _ emitted.nine)
  have three := constantOperand setup declared (cache _ _ emitted.three)
  have one := constantOperand setup declared (cache _ _ emitted.one)
  have two := constantOperand setup declared (cache _ _ emitted.two)
  have freshConst {n : String} {r : Ref} {v : UInt64} (t : RuntimeTemp n) (h : EntryConstant setup r w64 v) : n ≠ r.name := by
    obtain ⟨suffix, name⟩ := forms.refName h
    rw [name]
    exact t.neConstant suffix
  have prefixCode (j : Nat) (h : j < c.preamble.body.size) : c.write.body[j]? = c.preamble.body[j]? :=
    Array.getElem?_append_left h
  have guardDistinct : c.testName ≠ c.countName := fun eq =>
    (List.nodup_cons.mp split1.1).1 (List.mem_singleton.mpr eq.symm)
  let code : RuntimeEventCode setup cap blocks c.write trap dispatch :=
    ⟨c.countName, c.testName, c.limit, c.preamble, c.suffix, prefixCode, distinct, emitted.count,
      limit, freshConst emitted.guardNames.1 limit, guardDistinct, hwrite, rfl, trapAt, trapArgs, dispatchAt, dispatchArgs,
      zero, eight, nine, three, one, two, rfl, rfl, rfl, rfl, rfl, by
        intro j ref h
        have temp := emitted.prefixNames j
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [emitted.count]; exact (noGuard (List.mem_append.mpr (.inl (preMem j)))).1
        · exact freshConst temp zero
        · exact freshConst temp eight
        · exact freshConst temp nine
        · exact freshConst temp three
        · exact runtimeInputTemp temp (by simp)
        · exact runtimeInputTemp temp (by simp)
        · exact runtimeInputTemp temp (by simp)
        · exact runtimeInputTemp temp (by simp)
        · exact runtimeInputTemp temp (by simp)
        · exact freshConst temp one
        · exact freshConst temp two, by
        intro ref h hit
        change ref.name ∈ c.writes at hit
        have temp := emitted.suffixNames _ hit
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [show c.suffix.count.name = c.countName from congrArg Ref.name emitted.count] at hit
          exact (noGuard (List.mem_append.mpr (.inr hit))).1 rfl
        · exact noSuffix 7 hit
        · exact noSuffix 6 hit
        · exact runtimeInputTemp temp (show addrRef ∈ _ by simp) rfl
        · exact noSuffix 1 hit
        · exact freshConst temp one rfl
        · exact freshConst temp two rfl, by
        intro name known
        exact ⟨(tempPreservedName emitted.guardNames.2 (.inl known)).symm,
          (tempPreservedName emitted.guardNames.1 (.inl known)).symm⟩, by
        intro name known j
        exact tempPreservedName (emitted.prefixNames j) (.inl known), by
        intro name known hit
        exact tempPreservedName (emitted.suffixNames _ hit) (.inl known) rfl, by
        intro ref h
        exact ⟨(runtimeInputTemp emitted.guardNames.2 h).symm, (runtimeInputTemp emitted.guardNames.1 h).symm⟩, by
        intro n w v declaration
        obtain ⟨suffix, _, _, eq⟩ := forms _ declaration
        have hn := (Instruction.bind.inj eq).1
        have fresh (key : String) (temp : RuntimeTemp key) : key ≠ n := by
          rw [hn]; exact temp.neConstant suffix
        exact ⟨⟨(fresh _ emitted.guardNames.2).symm, (fresh _ emitted.guardNames.1).symm⟩,
          fun j => fresh _ (emitted.prefixNames j), fun hit => fresh _ (emitted.suffixNames _ hit) rfl⟩⟩
  have notResume {key : String} (t : RuntimeTemp key) : key ≠ "%resume" := t.neSecond (by decide)
  exact ⟨code, hguard, ⟨(notResume emitted.guardNames.2).symm, (notResume emitted.guardNames.1).symm⟩,
    fun j => notResume (emitted.prefixNames j), fun hit => notResume (emitted.suffixNames _ hit) rfl⟩

end Silmaril.Proofs.Machine.BNIL.VeIRSound
