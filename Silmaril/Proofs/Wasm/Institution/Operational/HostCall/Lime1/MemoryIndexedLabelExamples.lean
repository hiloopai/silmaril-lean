module

import Silmaril.Wasm.Institution.Operational.HostCall.Lime1.IndexedLoop.Thms
import Silmaril.Wasm.Institution.Operational.MemoryWrite.Thms

namespace Silmaril.Wasm.Institution.Operational.HostCall.Lime1.MemoryIndexedLabelExamples

open Execution.Runtime (Frame FuncInst ModuleInst Value)
open Wasm.Lime1.Execution
open CallContinuation.OuterCall (Declaration)
open CallContinuation.OuterCall.Ranked
open IndexedLoop (Edge Program call_run_iff producerType)

private abbrev i32 := Value.int .i32
private abbrev i64 := Value.int .i64

private def initial : ByteArray := ⟨#[0, 0, 0, 8, 0, 9, 0, 0, 0, 7]⟩
private def afterThen : ByteArray := ⟨#[0, 1, 0, 0, 0, 9, 0, 0, 0, 7]⟩
private def afterElse : ByteArray := ⟨#[0, 0, 0, 8, 0, 0, 0, 0, 0, 7]⟩
private def afterLoopTail : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 7]⟩
private def afterBlockTail : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩
private def signature : Wasm.Lime1.FuncType := ⟨[.int .i32], [.int .i64]⟩
private def calleeType : Wasm.Lime1.FuncType := ⟨[.int .i32], [.int .i32, .int .i64]⟩
private def calleeModule : ModuleInst := { types := [calleeType, signature], memories := [⟨0⟩] }
private def decl : Declaration :=
  ⟨calleeModule, ⟨0⟩, calleeType.params, [.int .i32, .int .i64], calleeType.results⟩
private def getGuard : Graph.Memory32.Op := .ranked (.numeric (.get ⟨0⟩))
private def getZero : Graph.Memory32.Op := .ranked (.numeric (.get ⟨1⟩))
private def getResult : Graph.Memory32.Op := .ranked (.numeric (.get ⟨2⟩))
private def skipped : List Graph.Memory32.Op := [getGuard, getZero, .store 0]
private def test : Graph.Memory32.Op := .ranked (.brIf ⟨0⟩ signature.results)
private def left : List Graph.Memory32.Op := [getGuard, .store 0, getResult, getGuard, test] ++ skipped
private def right : List Graph.Memory32.Op := [getZero, .store 4, getResult]
private def controlType : MemoryCallee.ControlType := .indexed ⟨1⟩ signature
private def conditional : Graph.Memory32.Op := controlType.ifOp left right
private def storeZero (offset : Fin (2 ^ 32)) : List Graph.Memory32.Op := [getZero, getZero, .store offset]
private def loopTail : List Graph.Memory32.Op := storeZero 0
private def blockTail : List Graph.Memory32.Op := storeZero 6
private def loopExit : Graph.Memory32.Op := .ranked (.brIf ⟨1⟩ signature.results)
private def afterIf : List Graph.Memory32.Op := getGuard :: loopExit :: loopTail
private def loopBody : List Graph.Memory32.Op := getGuard :: conditional :: afterIf
private def loop : Graph.Memory32.Op := controlType.loopOp loopBody
private def blockBody : List Graph.Memory32.Op := loop :: blockTail
private def block : Graph.Memory32.Op := controlType.blockOp blockBody
private def saved : List Value := [i32 23]

private def fn : Graph.Memory32.Function := ⟨decl, 0, saved ++ [i32 1], [block]⟩
private def target : MemoryTarget := ⟨⟨0⟩, fn⟩
private def table : Execution.Runtime.TableInst := ⟨[some target.address], none⟩
private def site : IndirectSite := ⟨⟨table, ⟨1⟩, calleeType⟩, ⟨[]⟩, [some fn], .ranked⟩

example : fn.WellTyped fn.initial fn.code := by unfold Graph.Memory32.Function.WellTyped; decide
example : block.supported = false := rfl
example : conditional.supported = false := rfl

example : ¬ fn.WellTyped fn.initial [.indexedBlock ⟨2⟩ signature blockBody] := by
  unfold Graph.Memory32.Function.WellTyped
  decide

example : ¬ fn.WellTyped (fn.initial ++ [i32 0]) [.indexedIf ⟨0⟩ signature left right] := by
  unfold Graph.Memory32.Function.WellTyped
  decide

example : ¬ fn.WellTyped (saved ++ [i64 1]) fn.code := by unfold Graph.Memory32.Function.WellTyped; decide

example : ¬ fn.WellTyped (fn.initial ++ [i64 0]) [conditional] := by
  unfold Graph.Memory32.Function.WellTyped
  decide

-- The loop-style parameter signature cannot be used as the exit payload.
example : ¬ fn.WellTyped (fn.initial ++ [i32 0])
    [controlType.ifOp ([getGuard, .store 0, getResult, getGuard, .ranked (.brIf ⟨0⟩ signature.params)] ++ skipped)
      right] := by
  unfold Graph.Memory32.Function.WellTyped
  decide

-- Both arms must produce the result even if the current i32 guard chooses one.
example : ¬ fn.WellTyped (fn.initial ++ [i32 1])
    [controlType.ifOp left [getZero, .store 4, getZero]] := by unfold Graph.Memory32.Function.WellTyped; decide

-- The loop-crossing branch must use the enclosing block's i64 results.
example : ¬ fn.WellTyped fn.initial
    [controlType.blockOp (controlType.loopOp
      ([getGuard, conditional, getGuard, .ranked (.brIf ⟨1⟩ signature.params)] ++ loopTail)
      :: blockTail)] := by
  unfold Graph.Memory32.Function.WellTyped
  decide

private def functionResult : List NumType := [.int .i64] ++ calleeType.results
private def enclosingType : Wasm.Lime1.FuncType := ⟨[.int .i64], functionResult⟩
private def prepare : Site Nat := ⟨⟨3⟩, ⟨[.int .i32], [.int .i32, .int .i32]⟩, 1⟩
private def program : Program Nat where
  module := {
    types := [IndexedLoop.signature, calleeType, enclosingType]
    funcs := [⟨2⟩, ⟨3⟩], tables := [⟨0⟩], memories := [⟨0⟩] }
  rootAddress := ⟨1⟩
  loopIndex := ⟨0⟩
  producerIndex := ⟨0⟩
  producerAddress := ⟨2⟩
  producerCode := 0
  continuation := [.call ⟨1⟩ prepare, .callIndirect site]
  saved := 99
  functionIndex := ⟨2⟩
  functionResults := functionResult

private def caller : Frame := ⟨[i32 17], { funcs := [program.rootAddress] }⟩
private def base : Store Nat :=
  { memories := [⟨initial, some 1⟩], tables := [table], funcs :=
    [.wasm calleeType calleeModule target.code, .wasm program.functionType program.module program.function,
      .host producerType 0, .host prepare.type 1] }
private def mem : Memory32 base := ⟨⟨0⟩, ⟨initial, some 1⟩, rfl, .fixed⟩
private def host : HostSemantics Nat := fun code store args outcome =>
  match code with
  | 0 => store = base ∧ args = [i64 7] ∧ ∃ guard : BitVec 32,
      outcome = .returned base (.values [i32 guard, i64 88, i32 0])
  | 1 => store = base ∧ ∃ guard : BitVec 32, args = [i32 guard] ∧
      outcome = .returned base (.values [i32 guard, i32 0])
  | _ => False

private theorem registered {callee : MemoryTarget} (found : site.memoryLookup callee.address = some callee.fn) :
    callee = target := by
  rcases callee with ⟨⟨address⟩, entry⟩
  cases address <;> simp_all [IndirectSite.memoryLookup, site, target]

private theorem tableEntry {a : Execution.Runtime.FuncAddr} (entry : some a ∈ site.table.refs) :
    a = target.address := by simpa [site, table] using entry

private theorem linked : site.Linked base program.module := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro a entry found
    simp [site, Graph.Program.lookup] at found
  · intro a entry
    obtain rfl := tableEntry entry
    exact ⟨.wasm calleeType calleeModule target.code, rfl, fun _ => .inr ⟨fn, rfl, rfl⟩⟩

private theorem graphLinked : site.MemoryLinked mem host := by
  constructor
  · intro callee found
    obtain rfl := registered found
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro callee found call used
    obtain rfl := registered found
    simp [target, fn, block, blockBody, conditional, controlType, MemoryCallee.ControlType.blockOp,
      MemoryCallee.ControlType.ifOp, MemoryCallee.ControlType.loopOp, loop, loopBody, afterIf, loopExit,
      loopTail, blockTail, storeZero, left, right, skipped, test, getGuard, getZero, getResult,
      Graph.Memory32.Function.targets, Graph.Memory32.Op.targets, Graph.Memory32.codeTargets, Graph.Op.targets] at used
  · intro callee found index ty used
    obtain rfl := registered found
    simp [target, fn, block, blockBody, conditional, controlType, MemoryCallee.ControlType.blockOp,
      MemoryCallee.ControlType.ifOp, MemoryCallee.ControlType.loopOp, loop, loopBody, afterIf, loopExit,
      loopTail, blockTail, storeZero, left, right, skipped, test, getGuard, getZero, getResult,
      MemoryTarget.sourceOps, MemoryTarget.descendants] at used

private theorem programChecked : program.Checked mem caller ⟨0⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, .call (site := prepare) (saved := [.int .i64]) rfl
    (show prepare.Allocated base from rfl) (.callIndirect (saved := [.int .i64]) linked .nil), rfl, rfl⟩

private theorem programContract : program.Contract mem host := by
  have prepared : prepare.Contract mem host := by
    intro _ _ _ _ _ _ answer
    obtain ⟨_, _, _, eq⟩ := answer
    cases eq
    exact ⟨initial, rfl, rfl, rfl⟩
  have dispatched : site.Contract mem host := by
    refine ⟨?_, graphLinked⟩
    intro a code entry allocated
    obtain rfl := tableEntry entry
    cases (show some (.wasm calleeType calleeModule target.code : FuncInst Wasm.Lime1.Func Nat) =
      some (.host calleeType code) from allocated)
  constructor
  · intro _ _ _ _ _ _ answer
    obtain ⟨_, _, _, eq⟩ := answer
    cases eq
    exact ⟨initial, rfl, rfl, rfl⟩
  · exact .call prepared (.callIndirect dispatched .nil)

private def launch : Config Nat := ⟨base, caller, values [i64 7] ++ [.source (.call ⟨0⟩)]⟩
private abbrev Path := Relation.ReflTransGen (Edge program mem host 7) ⟨initial, .source⟩
private abbrev BodyPath (bytes : ByteArray) (phase : Continuation.Phase Nat) :=
  Path ⟨bytes, .continuation phase []⟩
private abbrev CalleePath (bytes : ByteArray) (phase : MemoryCallee.Phase Nat) :=
  BodyPath bytes (.memory [i64 99] site target phase [])

private theorem CalleePath.step {bytes written : ByteArray} {p q : MemoryCallee.Phase Nat}
    (path : CalleePath bytes p) (step : MemoryCallee.Edge mem host site target bytes p written q) :
    BodyPath written (.afterMemory [i64 99] site target [] q) :=
  path.tail (.continuation (.memory step))

private def inBlock (guard : BitVec 32) (phase : MemoryCallee.Phase Nat) : MemoryCallee.Phase Nat :=
  .arm [i32 guard] saved controlType phase []
private def inLoop (guard : BitVec 32) (phase : MemoryCallee.Phase Nat) : MemoryCallee.Phase Nat :=
  inBlock guard (.loop [i32 guard] [] controlType loopBody phase blockTail)
private def inIf (guard : BitVec 32) (phase : MemoryCallee.Phase Nat) : MemoryCallee.Phase Nat :=
  inLoop guard (.arm [i32 guard] [] controlType phase afterIf)

private theorem atSelect (guard : BitVec 32) :
    CalleePath initial (inLoop guard (.ifBlock [i32 guard] [i32 1] controlType
      (MemoryCallee.selectArm guard left right) afterIf)) := by
  have pending : Path ⟨initial, .producerInvoke 7⟩ :=
    ((((Relation.ReflTransGen.single (.control .resolve)).tail (.control .enter)).tail
      (.control .readLocal)).tail (.control (.openLoop 7))).tail (.control (.resolveProducer 7))
  have answered : Path ⟨initial, .test guard 88 0⟩ :=
    pending.tail (.producerReturns rfl ⟨rfl, rfl, guard, rfl⟩)
  have loopDone : BodyPath initial (.source [i64 99, i32 guard] program.continuation) :=
    (((answered.tail (.control (.test guard 88 0))).tail (.control (.dropInput guard 88))).tail
      (.control (.loopResult guard)))
  have preparing : BodyPath initial (.invoke [i64 99] prepare [i32 guard] [.callIndirect site]) :=
    loopDone.tail (.continuation (.resolve (saved := [i64 99]) (args := [i32 guard]) rfl))
  have dispatch : BodyPath initial (.source [i64 99, i32 guard, i32 0] [.callIndirect site]) :=
    preparing.tail (.continuation (.returned (vs := [i32 guard, i32 0]) rfl rfl ⟨rfl, guard, rfl, rfl⟩))
  have callee : CalleePath initial (.invoke [i32 guard]) :=
    dispatch.tail (.continuation (.callIndirect (saved := [i64 99]) (args := [i32 guard]) rfl
      (.memory (callee := target) rfl rfl (show target.Allocated base from rfl) rfl)))
  have entered : CalleePath initial (.body [i32 guard] fn.initial fn.code) := callee.step .enter
  have block : CalleePath initial (inBlock guard (.body [i32 guard] [i32 1] blockBody)) :=
    entered.step (.blockEnter (saved := saved) (params := [i32 1]) (type := controlType) rfl)
  have loopEntered : CalleePath initial (inLoop guard (.body [i32 guard] [i32 1] loopBody)) :=
    block.step (.armStep rfl (.loopEnter (saved := []) (params := [i32 1]) (type := controlType) rfl))
  have condition : CalleePath initial (inLoop guard (.body [i32 guard] [i32 1, i32 guard] (conditional :: afterIf))) :=
    loopEntered.step (.armStep rfl (.loopStep rfl (.get (v := i32 guard) rfl)))
  exact condition.step (.armStep rfl (.loopStep rfl (.ifSelect (type := controlType) (stack := [i32 1]))))

private theorem opened (guard : BitVec 32) :
    CalleePath initial (inIf guard (.body [i32 guard] [i32 1] (MemoryCallee.selectArm guard left right))) :=
  (atSelect guard).step (.armStep rfl (.loopStep rfl
    (.ifEnter (saved := []) (params := [i32 1]) (type := controlType) rfl)))

-- Selection keeps the address on the live loop stack until block entry.
example : Steps host launch ⟨mem.store initial, caller, program.functionCode 7
    (values [i64 99] ++ MemoryWrite.limeActivationCode 2 (decl.frame [i32 1]) [] []
      (values saved ++ [.label 1 [] ([.label 1 [.loop (.typeIdx ⟨1⟩) (MemoryCallee.expr loopBody)]
        (values [i32 1] ++ .source (.block (.typeIdx ⟨1⟩) (MemoryCallee.expr left)) :: MemoryCallee.code afterIf)]
        ++ MemoryCallee.code blockTail)]))⟩ :=
  (call_run_iff (arg := 7) programChecked programContract).mpr ⟨_, atSelect 1, rfl, rfl⟩

private theorem finish {bytes : ByteArray} {guard : BitVec 32}
    (resumed : CalleePath bytes (.body [i32 guard] [i32 23, i64 0] [])) (live : mem.Live bytes) :
    Steps host launch ⟨mem.store bytes, caller, values [i64 99, i32 23, i64 0]⟩ := by
  have returned : CalleePath bytes (.exit [i32 guard] (.values [i32 23, i64 0])) := resumed.step .labelDone
  have callerBody : BodyPath bytes (.source [i64 99, i32 23, i64 0] []) := returned.step .frameDone
  exact (call_run_iff (arg := 7) programChecked programContract).mpr
    ⟨_, (callerBody.tail (.continuation .labelResult)).tail (.continuation .frameDone), live, rfl⟩

private theorem afterLeft : CalleePath afterThen (inLoop 1 (.body [i32 1] [i64 0] afterIf)) := by
  have entered : CalleePath initial (inIf 1 (.body [i32 1] [i32 1] left)) := opened 1
  have operand : CalleePath initial (inIf 1 (.body [i32 1] [i32 1, i32 1]
      ([.store 0, getResult, getGuard, test] ++ skipped))) :=
    entered.step (.armStep rfl (.loopStep rfl (.armStep rfl (.get (v := i32 1) rfl))))
  have stored : CalleePath afterThen (inIf 1 (.body [i32 1] [] ([getResult, getGuard, test] ++ skipped))) :=
    operand.step (.armStep rfl (.loopStep rfl (.armStep rfl (.store (saved := [])
      (MemoryWrite.fact_at (.write 1 1 afterThen (by decide)))))))
  have payload : CalleePath afterThen (inIf 1 (.body [i32 1] [i64 0] ([getGuard, test] ++ skipped))) :=
    stored.step (.armStep rfl (.loopStep rfl (.armStep rfl (.get (v := i64 0) rfl))))
  have guard : CalleePath afterThen (inIf 1 (.body [i32 1] [i64 0, i32 1] (test :: skipped))) :=
    payload.step (.armStep rfl (.loopStep rfl (.armStep rfl (.get (v := i32 1) rfl))))
  have pending : CalleePath afterThen (inIf 1 (.branch [i32 1] [i64 0] ⟨0⟩ signature.results skipped)) :=
    guard.step (.armStep rfl (.loopStep rfl (.armStep rfl (.brIf (stack := [i64 0]) (guard := 1)
      (depth := ⟨0⟩) (result := signature.results) (rest := skipped)))))
  exact pending.step (.armStep rfl (.loopStep rfl (.armStep rfl (.branchDone (scratch := []) (payload := [i64 0]) rfl))))

private theorem afterRight : CalleePath afterElse (inLoop 0 (.body [i32 0] [i64 0] afterIf)) := by
  have entered : CalleePath initial (inIf 0 (.body [i32 0] [i32 1] right)) := opened 0
  have operand : CalleePath initial (inIf 0 (.body [i32 0] [i32 1, i32 0] [.store 4, getResult])) :=
    entered.step (.armStep rfl (.loopStep rfl (.armStep rfl (.get (v := i32 0) rfl))))
  have stored : CalleePath afterElse (inIf 0 (.body [i32 0] [] [getResult])) :=
    operand.step (.armStep rfl (.loopStep rfl (.armStep rfl (.store (saved := [])
      (MemoryWrite.fact_at (.write 1 0 afterElse (by decide)))))))
  have payload : CalleePath afterElse (inIf 0 (.body [i32 0] [i64 0] [])) :=
    stored.step (.armStep rfl (.loopStep rfl (.armStep rfl (.get (v := i64 0) rfl))))
  exact payload.step (.armStep rfl (.loopStep rfl (.armStep rfl .labelDone)))

private theorem atLoopExit {bytes : ByteArray} {guard : BitVec 32}
    (path : CalleePath bytes (inLoop guard (.body [i32 guard] [i64 0] afterIf))) :
    CalleePath bytes (inLoop guard (.body [i32 guard] [i64 0, i32 guard] (loopExit :: loopTail))) :=
  path.step (.armStep rfl (.loopStep rfl (.get (v := i32 guard) rfl)))

private theorem pendingLoopExit :
    CalleePath afterThen (inLoop 1 (.branch [i32 1] [i64 0] ⟨1⟩ signature.results loopTail)) :=
  (atLoopExit afterLeft).step (.armStep rfl (.loopStep rfl
    (.brIf (stack := [i64 0]) (guard := 1) (depth := ⟨1⟩) (result := signature.results) (rest := loopTail))))

private theorem pendingBlockExit :
    CalleePath afterThen (inBlock 1 (.branch [i32 1] [i64 0] ⟨0⟩ signature.results blockTail)) :=
  pendingLoopExit.step (.armStep rfl (.loopStep rfl (.branchLower (by decide))))

-- The taken guard leaves a pending branch in a loop with an i32 restart input.
example : Steps host launch ⟨mem.store afterThen, caller, program.functionCode 7
    (values [i64 99] ++ MemoryWrite.limeActivationCode 2 (decl.frame [i32 1]) [] []
      (values saved ++ [.label 1 [] ([.label 1 [.loop (.typeIdx ⟨1⟩) (MemoryCallee.expr loopBody)]
        (values [i64 0] ++ .source (.br ⟨1⟩) :: MemoryCallee.code loopTail)] ++ MemoryCallee.code blockTail)]))⟩ :=
  (call_run_iff (arg := 7) programChecked programContract).mpr ⟨_, pendingLoopExit, rfl, rfl⟩

-- One native unwind discards the loop continuation and lowers the same
-- pending branch. The enclosing label's suffix remains pending at this step.
example : Steps host launch ⟨mem.store afterThen, caller, program.functionCode 7
    (values [i64 99] ++ MemoryWrite.limeActivationCode 2 (decl.frame [i32 1]) [] []
      (values saved ++ [.label 1 [] (values [i64 0] ++ .source (.br ⟨0⟩) :: MemoryCallee.code blockTail)]))⟩ :=
  (call_run_iff (arg := 7) programChecked programContract).mpr ⟨_, pendingBlockExit, rfl, rfl⟩

example : Steps host launch ⟨mem.store afterThen, caller, values [i64 99, i32 23, i64 0]⟩ :=
  finish (pendingBlockExit.step (.armStep rfl (.branchDone (scratch := []) (payload := [i64 0]) rfl))) rfl

-- Zero leaves the i64 in the loop. Both tails run before frame return.
example : Steps host launch ⟨mem.store afterBlockTail, caller, values [i64 99, i32 23, i64 0]⟩ := by
  have fell : CalleePath afterElse (inLoop 0 (.body [i32 0] [i64 0] loopTail)) :=
    (atLoopExit afterRight).step (.armStep rfl (.loopStep rfl
      (.brIf (stack := [i64 0]) (guard := 0) (depth := ⟨1⟩) (result := signature.results) (rest := loopTail))))
  have loopAddress : CalleePath afterElse (inLoop 0 (.body [i32 0] [i64 0, i32 0] [getZero, .store 0])) :=
    fell.step (.armStep rfl (.loopStep rfl (.get (v := i32 0) rfl)))
  have loopWord : CalleePath afterElse (inLoop 0 (.body [i32 0] [i64 0, i32 0, i32 0] [.store 0])) :=
    loopAddress.step (.armStep rfl (.loopStep rfl (.get (v := i32 0) rfl)))
  have loopStored : CalleePath afterLoopTail (inLoop 0 (.body [i32 0] [i64 0] [])) :=
    loopWord.step (.armStep rfl (.loopStep rfl (.store (saved := [i64 0])
      (MemoryWrite.fact_at (.write 0 0 afterLoopTail (by decide))))))
  have blockBody : CalleePath afterLoopTail (inBlock 0 (.body [i32 0] [i64 0] blockTail)) :=
    loopStored.step (.armStep rfl (.loopStep rfl .labelDone))
  have blockAddress : CalleePath afterLoopTail (inBlock 0 (.body [i32 0] [i64 0, i32 0] [getZero, .store 6])) :=
    blockBody.step (.armStep rfl (.get (v := i32 0) rfl))
  have blockWord : CalleePath afterLoopTail (inBlock 0 (.body [i32 0] [i64 0, i32 0, i32 0] [.store 6])) :=
    blockAddress.step (.armStep rfl (.get (v := i32 0) rfl))
  have blockStored : CalleePath afterBlockTail (inBlock 0 (.body [i32 0] [i64 0] [])) :=
    blockWord.step (.armStep rfl (.store (saved := [i64 0])
      (MemoryWrite.fact_at (.write 0 0 afterBlockTail (by decide)))))
  exact finish (blockStored.step (.armStep rfl .labelDone)) rfl

end Silmaril.Wasm.Institution.Operational.HostCall.Lime1.MemoryIndexedLabelExamples
