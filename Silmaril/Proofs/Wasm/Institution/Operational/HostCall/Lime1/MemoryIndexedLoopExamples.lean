module

import Silmaril.Wasm.Institution.Operational.HostCall.Lime1.IndexedLoop.Thms
import Silmaril.Wasm.Institution.Operational.MemoryQuery.Thms
import Silmaril.Wasm.Institution.Operational.MemoryWrite.Thms

namespace Silmaril.Wasm.Institution.Operational.HostCall.Lime1.MemoryIndexedLoopExamples

open Execution.Runtime (Frame FuncInst ModuleInst Value)
open Wasm.Lime1.Execution
open CallContinuation.OuterCall (Declaration)
open CallContinuation.OuterCall.Ranked
open IndexedLoop (Edge Program call_run_iff producerType)

private abbrev i32 := Value.int .i32
private abbrev i64 := Value.int .i64

private def initial : ByteArray := ⟨#[5, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0]⟩
private def restarted : ByteArray := ⟨#[0, 0, 0, 0, 1, 0, 0, 0, 4, 0, 0, 0]⟩
private def finished : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0]⟩
private def signature : Wasm.Lime1.FuncType := ⟨[.int .i32], [.int .i64]⟩
private def blockSignature : Wasm.Lime1.FuncType := ⟨[.int .i32], []⟩
private def calleeType : Wasm.Lime1.FuncType := ⟨[], [.int .i32, .int .i64]⟩
private def calleeModule : ModuleInst :=
  { types := [calleeType, signature, blockSignature], memories := [⟨0⟩] }
private def decl : Declaration :=
  ⟨calleeModule, ⟨0⟩, calleeType.params, [.int .i32, .int .i64], calleeType.results⟩
private def getZero : Graph.Memory32.Op := .ranked (.numeric (.get ⟨0⟩))
private def getResult : Graph.Memory32.Op := .ranked (.numeric (.get ⟨1⟩))
private def loopType : MemoryCallee.ControlType := .indexed ⟨1⟩ signature
private def blockType : MemoryCallee.ControlType := .indexed ⟨2⟩ blockSignature
private def ifType : MemoryCallee.ControlType := .unindexed none
private def onZero : List Graph.Memory32.Op := [getZero, .store 0, getResult]
private def loopPrefix : List Graph.Memory32.Op := [.load 0, getZero, .load 0, getZero, getZero, .store 0]
private def blockTail : List Graph.Memory32.Op := [.store 0]
private def ifTail : List Graph.Memory32.Op := [getZero, getZero, .store 8]
private def transfer (depth : LabelIdx) (payload : List NumType) : List Graph.Memory32.Op :=
  [getZero, .load 8, getZero, .load 8, .ranked (.brIf depth payload)] ++ blockTail
private def blockBody : List Graph.Memory32.Op := transfer ⟨2⟩ signature.params
private def onNonzero : List Graph.Memory32.Op := [getZero, blockType.blockOp blockBody] ++ ifTail
private def choice : Graph.Memory32.Op := ifType.ifOp onNonzero []
private def loopBody : List Graph.Memory32.Op := loopPrefix ++ choice :: onZero
private def loopOp : Graph.Memory32.Op := loopType.loopOp loopBody

private def fn : Graph.Memory32.Function := ⟨decl, 0, [i32 23, i32 0], [loopOp]⟩
private def target : MemoryTarget := ⟨⟨0⟩, fn⟩
private def table : Execution.Runtime.TableInst := ⟨[some target.address], none⟩
private def site : IndirectSite := ⟨⟨table, ⟨1⟩, calleeType⟩, ⟨[]⟩, [some fn], .ranked⟩

example : fn.WellTyped fn.initial fn.code := by unfold Graph.Memory32.Function.WellTyped; decide
example : loopOp.supported = false := rfl

-- The active module must supply the declared signature at the requested index.
example : ¬ fn.WellTyped fn.initial [.indexedLoop ⟨3⟩ signature loopBody] := by
  unfold Graph.Memory32.Function.WellTyped
  decide

example : ¬ fn.WellTyped fn.initial [.indexedLoop ⟨0⟩ signature loopBody] := by
  unfold Graph.Memory32.Function.WellTyped
  decide

example : ¬ fn.WellTyped [i32 23, i64 0] fn.code := by unfold Graph.Memory32.Function.WellTyped; decide

private def loopWithTransfer (depth : LabelIdx) (payload : List NumType) : Graph.Memory32.Op :=
  loopType.loopOp (loopPrefix ++ ifType.ifOp
    ([getZero, blockType.blockOp (transfer depth payload)] ++ ifTail) [] :: onZero)

-- The target of depth two is the outer loop. Its result signature is wrong here.
example : ¬ fn.WellTyped fn.initial [loopWithTransfer ⟨2⟩ signature.results] := by
  unfold Graph.Memory32.Function.WellTyped
  decide

example : ¬ fn.WellTyped fn.initial [loopWithTransfer ⟨4⟩ signature.params] := by
  unfold Graph.Memory32.Function.WellTyped
  decide

example : MemoryTarget.supportedOp false (loopWithTransfer ⟨4⟩ signature.params) = false := by decide

-- This i64 matches the branch annotation and the normal loop result.
-- The only incompatible signature is the target loop's i32 restart input.
private def resultAsRestart (branch : List Graph.Memory32.Op) : Graph.Memory32.Op :=
  loopType.loopOp [getZero, .store 0, getZero,
    .if_ (some (.int .i64)) (getResult :: branch) [getResult]]

example : fn.WellTyped fn.initial [resultAsRestart []] := by
  unfold Graph.Memory32.Function.WellTyped
  decide

example : ¬ fn.WellTyped fn.initial
    [resultAsRestart [getZero, .ranked (.brIf ⟨1⟩ signature.results)]] := by
  unfold Graph.Memory32.Function.WellTyped
  decide

-- A depth-zero restart of the same indexed loop remains available.
example : fn.WellTyped fn.initial
    [loopType.loopOp (loopPrefix ++ .ranked (.brIf ⟨0⟩ signature.params) :: onZero)] := by
  unfold Graph.Memory32.Function.WellTyped
  decide

example : MemoryTarget.supportedOp false
    (.indexedLoop ⟨1⟩ ⟨[.int .i32, .int .i32], [.int .i64]⟩ loopBody) = false := by decide

private def exitLoop (depth : LabelIdx) : Graph.Memory32.Op :=
  .if_ (some (.int .i64))
    [getZero, .indexedLoop ⟨1⟩ signature
      [getZero, .store 0, getResult, getZero, .ranked (.brIf depth signature.results)]]
    [getResult]

-- An innermost loop may exit directly to its enclosing explicit arm.
example : fn.WellTyped fn.initial [exitLoop ⟨1⟩] := by unfold Graph.Memory32.Function.WellTyped; decide
example : MemoryTarget.supportedOp false (exitLoop ⟨1⟩) = true := by decide

-- A deeper transfer may also exit to an explicit label across a loop.
private def crossTwoLabels : Graph.Memory32.Op :=
  .if_ (some (.int .i64)) [getZero, exitLoop ⟨2⟩] [getResult]

example : fn.WellTyped fn.initial [crossTwoLabels] := by unfold Graph.Memory32.Function.WellTyped; decide
example : MemoryTarget.supportedOp false crossTwoLabels = true := by decide

private def functionResult : List NumType := [.int .i64] ++ calleeType.results
private def enclosingType : Wasm.Lime1.FuncType := ⟨[.int .i64], functionResult⟩
private def program : Program Nat where
  module := {
    types := [IndexedLoop.signature, calleeType, enclosingType]
    funcs := [⟨2⟩], tables := [⟨0⟩], memories := [⟨0⟩] }
  rootAddress := ⟨1⟩
  loopIndex := ⟨0⟩
  producerIndex := ⟨0⟩
  producerAddress := ⟨2⟩
  producerCode := 0
  continuation := [.callIndirect site]
  saved := 99
  functionIndex := ⟨2⟩
  functionResults := functionResult

private def caller : Frame := ⟨[i32 17], { funcs := [program.rootAddress] }⟩
private def base : Store Nat :=
  { memories := [⟨initial, some 1⟩], tables := [table], funcs :=
    [.wasm calleeType calleeModule target.code, .wasm program.functionType program.module program.function,
      .host producerType 0] }
private def mem : Memory32 base := ⟨⟨0⟩, ⟨initial, some 1⟩, rfl, .fixed⟩
private def host : HostSemantics Nat := fun code store args outcome =>
  code = 0 ∧ store = base ∧ args = [i64 7] ∧ outcome = .returned base (.values [i32 0, i64 88, i32 0])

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
    simp [target, fn, loopOp, loopType, MemoryCallee.ControlType.loopOp, MemoryCallee.ControlType.ifOp,
      MemoryCallee.ControlType.blockOp, loopBody, loopPrefix, choice, ifType, onNonzero, blockType, blockBody,
      transfer, blockTail, ifTail, onZero, getZero, getResult,
      Graph.Memory32.Function.targets, Graph.Memory32.Op.targets, Graph.Memory32.codeTargets, Graph.Op.targets] at used
  · intro callee found index ty used
    obtain rfl := registered found
    simp [target, fn, loopOp, loopType, MemoryCallee.ControlType.loopOp, MemoryCallee.ControlType.ifOp,
      MemoryCallee.ControlType.blockOp, loopBody, loopPrefix, choice, ifType, onNonzero, blockType, blockBody,
      transfer, blockTail, ifTail, onZero, getZero, getResult,
      MemoryTarget.sourceOps, MemoryTarget.descendants] at used

private theorem programChecked : program.Checked mem caller ⟨0⟩ := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, .callIndirect (saved := [.int .i64]) linked .nil, rfl, rfl⟩

private theorem programContract : program.Contract mem host := by
  have dispatched : site.Contract mem host := by
    refine ⟨?_, graphLinked⟩
    intro a code entry allocated
    obtain rfl := tableEntry entry
    cases (show some (.wasm calleeType calleeModule target.code : FuncInst Wasm.Lime1.Func Nat) =
      some (.host calleeType code) from allocated)
  constructor
  · intro _ _ _ _ _ _ answer
    cases answer.2.2.2
    exact ⟨initial, rfl, rfl, rfl⟩
  · exact .callIndirect dispatched .nil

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

private def inLoop (phase : MemoryCallee.Phase Nat) : MemoryCallee.Phase Nat :=
  .loop [] [i32 23] loopType loopBody phase []

private theorem atEntry : CalleePath initial (.body [] [i32 23, i32 0] [loopOp]) := by
  have pending : Path ⟨initial, .producerInvoke 7⟩ :=
    ((((Relation.ReflTransGen.single (.control .resolve)).tail (.control .enter)).tail
      (.control .readLocal)).tail (.control (.openLoop 7))).tail (.control (.resolveProducer 7))
  have answered : Path ⟨initial, .test 0 88 0⟩ := pending.tail (.producerReturns rfl ⟨rfl, rfl, rfl, rfl⟩)
  have dispatch : BodyPath initial (.source [i64 99, i32 0] program.continuation) :=
    (((answered.tail (.control (.test 0 88 0))).tail (.control (.dropInput 0 88))).tail (.control (.loopResult 0)))
  have callee : CalleePath initial (.invoke []) :=
    dispatch.tail (.continuation (.callIndirect (saved := [i64 99]) (args := []) rfl
      (.memory (callee := target) rfl rfl (show target.Allocated base from rfl) rfl)))
  exact callee.step .enter

private theorem atTest {bytes : ByteArray} {param next guard : BitVec 32}
    (opened : CalleePath bytes (inLoop (.body [] [i32 param] loopBody)))
    (readNext : MemoryQuery.EdgeAt bytes 0 (.load param) (.value next))
    (readGuard : MemoryQuery.EdgeAt bytes 0 (.load 0) (.value guard))
    (clear : MemoryWrite.EdgeAt bytes 0 (.store 0 0) (.written restarted)) :
    CalleePath restarted (inLoop (.body [] [i32 next, i32 guard] (choice :: onZero))) := by
  have nextValue : CalleePath bytes (inLoop (.body [] [i32 next]
      ([getZero, .load 0, getZero, getZero, .store 0] ++ choice :: onZero))) :=
    opened.step (.loopStep rfl (.load (saved := []) readNext))
  have address : CalleePath bytes (inLoop (.body [] [i32 next, i32 0]
      ([.load 0, getZero, getZero, .store 0] ++ choice :: onZero))) :=
    nextValue.step (.loopStep rfl (.get (v := i32 0) rfl))
  have tested : CalleePath bytes (inLoop (.body [] [i32 next, i32 guard]
      ([getZero, getZero, .store 0] ++ choice :: onZero))) :=
    address.step (.loopStep rfl (.load (saved := [i32 next]) readGuard))
  have writeAddress : CalleePath bytes (inLoop (.body [] [i32 next, i32 guard, i32 0]
      ([getZero, .store 0] ++ choice :: onZero))) :=
    tested.step (.loopStep rfl (.get (v := i32 0) rfl))
  have writeWord : CalleePath bytes (inLoop (.body [] ([i32 next, i32 guard] ++ [i32 0, i32 0])
      (.store 0 :: choice :: onZero))) :=
    writeAddress.step (.loopStep rfl (.get (v := i32 0) rfl))
  exact writeWord.step (.loopStep rfl (.store (saved := [i32 next, i32 guard]) clear))

private def inIf (phase : MemoryCallee.Phase Nat) : MemoryCallee.Phase Nat :=
  inLoop (.arm [] [i32 5] ifType phase onZero)

private def inBlock (phase : MemoryCallee.Phase Nat) : MemoryCallee.Phase Nat :=
  inIf (.arm [] [] blockType phase ifTail)

private theorem pendingBranch :
    CalleePath restarted (inBlock (.branch [] [i32 0, i32 4] ⟨2⟩ signature.params blockTail)) := by
  have opened : CalleePath initial (inLoop (.body [] [i32 0] loopBody)) :=
    atEntry.step (.loopEnter (saved := [i32 23]) (params := [i32 0]) (type := loopType) rfl)
  have tested := atTest opened
    (MemoryQuery.fact_at (.load 0 5 (by decide)))
    (MemoryQuery.fact_at (.load 0 5 (by decide)))
    (MemoryWrite.fact_at (.write 0 0 restarted (by decide)))
  have chosen : CalleePath restarted (inLoop (.ifBlock [] [i32 5] ifType onNonzero onZero)) :=
    tested.step (.loopStep rfl (.ifSelect (stack := [i32 5]) (type := ifType)))
  have arm : CalleePath restarted (inIf (.body [] [] onNonzero)) :=
    chosen.step (.loopStep rfl (.ifEnter (saved := [i32 5]) (params := []) rfl))
  have blockInput : CalleePath restarted (inIf (.body [] [i32 0] (blockType.blockOp blockBody :: ifTail))) :=
    arm.step (.loopStep rfl (.armStep rfl (.get (v := i32 0) rfl)))
  have entered : CalleePath restarted (inBlock (.body [] [i32 0] blockBody)) :=
    blockInput.step (.loopStep rfl (.armStep rfl
      (.blockEnter (saved := []) (params := [i32 0]) (type := blockType) rfl)))
  have address : CalleePath restarted (inBlock (.body [] [i32 0, i32 0]
      ([.load 8, getZero, .load 8, .ranked (.brIf ⟨2⟩ signature.params)] ++ blockTail))) :=
    entered.step (.loopStep rfl (.armStep rfl (.armStep rfl (.get (v := i32 0) rfl))))
  have payload : CalleePath restarted (inBlock (.body [] [i32 0, i32 4]
      ([getZero, .load 8, .ranked (.brIf ⟨2⟩ signature.params)] ++ blockTail))) :=
    address.step (.loopStep rfl (.armStep rfl (.armStep rfl
      (.load (saved := [i32 0]) (MemoryQuery.fact_at (.load 0 4 (by decide)))))))
  have guardAddress : CalleePath restarted (inBlock (.body [] [i32 0, i32 4, i32 0]
      ([.load 8, .ranked (.brIf ⟨2⟩ signature.params)] ++ blockTail))) :=
    payload.step (.loopStep rfl (.armStep rfl (.armStep rfl (.get (v := i32 0) rfl))))
  have guard : CalleePath restarted (inBlock (.body [] [i32 0, i32 4, i32 4]
      (.ranked (.brIf ⟨2⟩ signature.params) :: blockTail))) :=
    guardAddress.step (.loopStep rfl (.armStep rfl (.armStep rfl
      (.load (saved := [i32 0, i32 4]) (MemoryQuery.fact_at (.load 0 4 (by decide)))))))
  exact guard.step (.loopStep rfl (.armStep rfl (.armStep rfl
    (.brIf (stack := [i32 0, i32 4]) (depth := ⟨2⟩)
      (result := signature.params) (rest := blockTail) (guard := 4)))))

private theorem afterBlock :
    CalleePath restarted (inIf (.branch [] [i32 0, i32 4] ⟨1⟩ signature.params ifTail)) :=
  pendingBranch.step (.loopStep rfl (.armStep rfl (.armStep rfl (.branchLower (by decide)))))

private theorem atRestart :
    CalleePath restarted (inLoop (.branch [] [i32 5, i32 0, i32 4] ⟨0⟩ signature.params onZero)) :=
  afterBlock.step (.loopStep rfl (.armStep rfl (.branchLower (by decide))))

private theorem restartSource : CalleePath restarted (.body [] [i32 23, i32 4] [loopOp]) :=
  atRestart.step (.loopStep rfl (.loopRestart (scratch := [i32 5, i32 0]) (payload := [i32 4]) rfl))

private def nativeLoop : Wasm.Lime1.Instr := .loop (.typeIdx ⟨1⟩) (MemoryCallee.expr loopBody)

-- The guard leaves a pending branch in the indexed block.
example : Steps host launch ⟨mem.store restarted, caller, program.functionCode 7
    (values [i64 99] ++ MemoryWrite.limeActivationCode 2 (decl.frame []) [] []
      (values [i32 23] ++ [.label 1 [nativeLoop] (values [i32 5] ++
        [.label 0 [] ([.label 0 [] (values [i32 0, i32 4] ++
          .source (.br ⟨2⟩) :: MemoryCallee.code blockTail)] ++ MemoryCallee.code ifTail)] ++
        MemoryCallee.code onZero)]))⟩ :=
  (call_run_iff (arg := 7) programChecked programContract).mpr ⟨_, pendingBranch, rfl, rfl⟩

-- The block tail is gone. The conditional tail is still present.
example : Steps host launch ⟨mem.store restarted, caller, program.functionCode 7
    (values [i64 99] ++ MemoryWrite.limeActivationCode 2 (decl.frame []) [] []
      (values [i32 23] ++ [.label 1 [nativeLoop] (values [i32 5] ++
        [.label 0 [] (values [i32 0, i32 4] ++ .source (.br ⟨1⟩) :: MemoryCallee.code ifTail)] ++
        MemoryCallee.code onZero)]))⟩ :=
  (call_run_iff (arg := 7) programChecked programContract).mpr ⟨_, afterBlock, rfl, rfl⟩

-- The second unwind exposes the loop's pending restart, with its scratch still live.
example : Steps host launch ⟨mem.store restarted, caller, program.functionCode 7
    (values [i64 99] ++ MemoryWrite.limeActivationCode 2 (decl.frame []) [] []
      (values [i32 23] ++ [.label 1 [nativeLoop]
        (values [i32 5, i32 0, i32 4] ++ .source (.br ⟨0⟩) :: MemoryCallee.code onZero)]))⟩ :=
  (call_run_iff (arg := 7) programChecked programContract).mpr ⟨_, atRestart, rfl, rfl⟩

-- Restart has restored exactly the parameter above the saved operand.
example : Steps host launch ⟨mem.store restarted, caller, program.functionCode 7
    (values [i64 99] ++ MemoryWrite.limeActivationCode 2 (decl.frame []) [] []
      (values [i32 23, i32 4] ++ [.source nativeLoop]))⟩ :=
  (call_run_iff (arg := 7) programChecked programContract).mpr ⟨_, restartSource, rfl, rfl⟩

private theorem reopened : CalleePath restarted (inLoop (.body [] [i32 4] loopBody)) :=
  restartSource.step (.loopEnter (saved := [i32 23]) (params := [i32 4]) (type := loopType) rfl)

-- Entry uses the type index and moves only the parameter into the new label.
example : Steps host launch ⟨mem.store restarted, caller, program.functionCode 7
    (values [i64 99] ++ MemoryWrite.limeActivationCode 2 (decl.frame []) [] []
      (values [i32 23] ++ [.label 1 [nativeLoop] (values [i32 4] ++ MemoryCallee.code loopBody)]))⟩ :=
  (call_run_iff (arg := 7) programChecked programContract).mpr ⟨_, reopened, rfl, rfl⟩

-- Address 4 supplies a new store address on the second iteration. Using the
-- original address 0 again would leave byte 4 intact.
example : Steps host launch ⟨mem.store finished, caller, values [i64 99, i32 23, i64 0]⟩ := by
  have tested := atTest reopened
    (MemoryQuery.fact_at (.load 4 1 (by decide)))
    (MemoryQuery.fact_at (.load 0 0 (by decide)))
    (MemoryWrite.fact_at (.write 0 0 restarted (by decide)))
  have chosen : CalleePath restarted (inLoop (.ifBlock [] [i32 1] ifType [] onZero)) :=
    tested.step (.loopStep rfl (.ifSelect (stack := [i32 1]) (type := ifType)))
  have opened : CalleePath restarted (inLoop (.arm [] [i32 1] ifType (.body [] [] []) onZero)) :=
    chosen.step (.loopStep rfl (.ifEnter (saved := [i32 1]) (params := []) rfl))
  have fell : CalleePath restarted (inLoop (.body [] [i32 1] onZero)) :=
    opened.step (.loopStep rfl (.armStep rfl .labelDone))
  have store : CalleePath restarted (inLoop (.body [] [i32 1, i32 0] [.store 0, getResult])) :=
    fell.step (.loopStep rfl (.get (v := i32 0) rfl))
  have written : CalleePath finished (inLoop (.body [] [] [getResult])) :=
    store.step (.loopStep rfl (.store (saved := []) (MemoryWrite.fact_at (.write 1 0 finished (by decide)))))
  have loaded : CalleePath finished (inLoop (.body [] [i64 0] [])) :=
    written.step (.loopStep rfl (.get (v := i64 0) rfl))
  have returned : CalleePath finished (.body [] [i32 23, i64 0] []) :=
    loaded.step (.loopStep rfl .labelDone)
  have label : CalleePath finished (.exit [] (.values [i32 23, i64 0])) := returned.step .labelDone
  have resumed : BodyPath finished (.source [i64 99, i32 23, i64 0] []) := label.step .frameDone
  exact (call_run_iff (arg := 7) programChecked programContract).mpr
    ⟨_, (resumed.tail (.continuation .labelResult)).tail (.continuation .frameDone), rfl, rfl⟩

end Silmaril.Wasm.Institution.Operational.HostCall.Lime1.MemoryIndexedLoopExamples
