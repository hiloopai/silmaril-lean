module

import Silmaril.Wasm.Institution.Operational.HostCall.Lime1.IndexedLoop.Thms
import Silmaril.Wasm.Institution.Operational.HostCall.Lime1.Memory.Callee.Thms
import Silmaril.Wasm.Institution.Operational.MemoryQuery.Thms
import Silmaril.Wasm.Institution.Operational.MemoryWrite.Thms

namespace Silmaril.Wasm.Institution.Operational.HostCall.Lime1.MemoryLoopFunctionBranchExamples

open Execution.Runtime (Frame FuncInst ModuleInst Value)
open Wasm.Lime1.Execution
open CallContinuation.OuterCall (Declaration)
open CallContinuation.OuterCall.Ranked
open IndexedLoop (Edge Program call_run_iff producerType)

private abbrev i32 := Value.int .i32
private abbrev i64 := Value.int .i64

private def initial : ByteArray := ⟨#[0, 0, 0, 0, 9, 0, 0, 0, 8, 0, 0, 0, 7, 0, 0, 0]⟩
private def written : ByteArray := ⟨#[1, 0, 0, 0, 9, 0, 0, 0, 8, 0, 0, 0, 7, 0, 0, 0]⟩
private def afterBlock : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 7, 0, 0, 0]⟩
private def afterLoop : ByteArray := ⟨#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0]⟩
private def afterFunction : ByteArray := ⟨#[7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0]⟩
private def afterHost : ByteArray := ⟨#[1, 0, 0, 0, 9, 0, 0, 0, 8, 0, 0, 0, 7, 0, 0, 11]⟩
private def calleeType : Wasm.Lime1.FuncType := ⟨[.int .i32], [.int .i64, .int .i32]⟩
private def controlSignature : Wasm.Lime1.FuncType := ⟨[.int .i32], [.int .i64]⟩
private def controlType : MemoryCallee.ControlType := .indexed ⟨1⟩ controlSignature
private def calleeModule : ModuleInst := { types := [calleeType, controlSignature], memories := [⟨0⟩] }
private def decl : Declaration := ⟨calleeModule, ⟨0⟩, calleeType.params, [.int .i32, .int .i64], calleeType.results⟩
private def getGuard : Graph.Memory32.Op := .ranked (.numeric (.get ⟨0⟩))
private def getZero : Graph.Memory32.Op := .ranked (.numeric (.get ⟨1⟩))
private def getResult : Graph.Memory32.Op := .ranked (.numeric (.get ⟨2⟩))
private def test : Graph.Memory32.Op := .ranked (.brIf ⟨2⟩ calleeType.results)
private def blockTail : List Graph.Memory32.Op := [getZero, .store 4]
private def loopTail : List Graph.Memory32.Op := [getZero, getZero, .store 8]
private def functionTail : List Graph.Memory32.Op :=
  [getZero, getZero, .load 12, .store 0, getZero, .load 12]
private def blockBody (branch : Graph.Memory32.Op) : List Graph.Memory32.Op :=
  [getGuard, .store 0, getResult, getZero, getGuard, branch] ++ blockTail
private def loopBody (branch : Graph.Memory32.Op) : List Graph.Memory32.Op :=
  controlType.blockOp (blockBody branch) :: loopTail
private def codeWith (branch : Graph.Memory32.Op) : List Graph.Memory32.Op :=
  controlType.loopOp (loopBody branch) :: functionTail
private def fn : Graph.Memory32.Function := ⟨decl, 0, [i32 0], codeWith test⟩
private def target : MemoryTarget := ⟨⟨0⟩, fn⟩
private def table : Execution.Runtime.TableInst := ⟨[some target.address], none⟩
private def site : IndirectSite := ⟨⟨table, ⟨1⟩, calleeType⟩, ⟨[]⟩, [some fn], .ranked⟩

-- The i32 suffix matches the loop inputs but fails the function-result lookup.
example : ¬ fn.WellTyped fn.initial (codeWith (.ranked (.brIf ⟨2⟩ controlSignature.params))) := by
  unfold Graph.Memory32.Function.WellTyped
  decide

example : ¬ fn.WellTyped fn.initial (codeWith (.ranked (.brIf ⟨3⟩ calleeType.results))) := by
  unfold Graph.Memory32.Function.WellTyped
  decide

example : MemoryTarget.supportedCode false (codeWith (.ranked (.brIf ⟨3⟩ calleeType.results))) = false := by decide

private def prepare : Site Nat := ⟨⟨3⟩, ⟨[.int .i32], [.int .i32, .int .i32]⟩, 1⟩
private def observe : Site Nat := ⟨⟨4⟩, ⟨[.int .i64] ++ calleeType.results, [.int .i32]⟩, 2⟩
private def observeTail : List (Continuation.Op Nat) := [.call ⟨2⟩ observe]
private def dispatch : List (Continuation.Op Nat) := .callIndirect site :: observeTail
private def program : Program Nat where
  module := {
    types := [IndexedLoop.signature, calleeType], funcs := [⟨2⟩, ⟨3⟩, ⟨4⟩]
    tables := [⟨0⟩], memories := [⟨0⟩] }
  rootAddress := ⟨1⟩
  loopIndex := ⟨0⟩
  producerIndex := ⟨0⟩
  producerAddress := ⟨2⟩
  producerCode := 0
  continuation := .call ⟨1⟩ prepare :: dispatch
  saved := 99

private def caller : Frame := ⟨[i32 17], { funcs := [program.rootAddress] }⟩
private def base : Store Nat :=
  { memories := [⟨initial, some 1⟩], tables := [table], funcs :=
    [.wasm calleeType calleeModule target.code, .wasm program.functionType program.module program.function,
      .host producerType 0, .host prepare.type 1, .host observe.type 2] }
private def mem : Memory32 base := ⟨⟨0⟩, ⟨initial, some 1⟩, rfl, .fixed⟩
private def keep : List Value := [i64 99]
private def payload : List Value := [i64 0, i32 0]

private def host : HostSemantics Nat := fun code store args outcome =>
  match code with
  | 0 => store = base ∧ args = [i64 7] ∧ ∃ guard : BitVec 32,
      outcome = .returned base (.values [i32 guard, i64 88, i32 0])
  | 1 => store = base ∧ ∃ guard : BitVec 32, args = [i32 guard] ∧
      outcome = .returned base (.values [i32 guard, i32 0])
  | 2 => (store = mem.store written ∧ args = keep ++ payload ∧
          outcome = .returned (mem.store afterHost) (.values [i32 42])) ∨
      (store = mem.store afterFunction ∧ args = keep ++ [i64 0, i32 7] ∧
          outcome = .returned (mem.store afterFunction) (.values [i32 43]))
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
    simp [target, fn, codeWith, loopBody, blockBody, controlType, MemoryCallee.ControlType.loopOp, MemoryCallee.ControlType.blockOp,
      test, blockTail, loopTail, functionTail, getGuard, getZero, getResult,
      Graph.Memory32.Function.targets, Graph.Memory32.Op.targets, Graph.Memory32.codeTargets, Graph.Op.targets] at used
  · intro callee found index ty used
    obtain rfl := registered found
    simp [target, fn, codeWith, loopBody, blockBody, controlType, MemoryCallee.ControlType.loopOp, MemoryCallee.ControlType.blockOp,
      test, blockTail, loopTail, functionTail, getGuard, getZero, getResult, MemoryTarget.sourceOps, MemoryTarget.descendants] at used

private theorem programChecked : program.Checked mem caller ⟨0⟩ := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  exact .call (site := prepare) (saved := [.int .i64]) rfl
    (show prepare.Allocated base from rfl) (.callIndirect (saved := [.int .i64]) linked
      (.call (site := observe) (saved := []) rfl (show observe.Allocated base from rfl) .nil))

private theorem programContract : program.Contract mem host := by
  have prepared : prepare.Contract mem host := by
    intro _ _ _ _ _ _ answer
    obtain ⟨_, _, _, eq⟩ := answer
    cases eq
    exact ⟨initial, rfl, rfl, rfl⟩
  have observed : observe.Contract mem host := by
    intro _ _ _ _ _ _ answer
    rcases answer with ⟨_, _, eq⟩ | ⟨_, _, eq⟩ <;> cases eq
    · exact ⟨afterHost, rfl, rfl, rfl⟩
    · exact ⟨afterFunction, rfl, rfl, rfl⟩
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
  · exact .call prepared (.callIndirect dispatched (.call observed .nil))

private def launch : Config Nat := ⟨base, caller, values [i64 7] ++ [.source (.call ⟨0⟩)]⟩
private abbrev Path := Relation.ReflTransGen (Edge program mem host 7) ⟨initial, .source⟩
private abbrev BodyPath (bytes : ByteArray) (phase : Continuation.Phase Nat) :=
  Path ⟨bytes, .continuation phase []⟩
private abbrev CalleePath (bytes : ByteArray) (phase : MemoryCallee.Phase Nat) :=
  BodyPath bytes (.memory keep site target phase observeTail)

private theorem CalleePath.step {bytes written : ByteArray} {p q : MemoryCallee.Phase Nat}
    (path : CalleePath bytes p) (step : MemoryCallee.Edge mem host site target bytes p written q) :
    BodyPath written (.afterMemory keep site target observeTail q) :=
  path.tail (.continuation (.memory step))

private def inLoop (guard : BitVec 32) (phase : MemoryCallee.Phase Nat) : MemoryCallee.Phase Nat :=
  .loop [i32 guard] [] controlType (loopBody test) phase functionTail

private def inBlock (guard : BitVec 32) (phase : MemoryCallee.Phase Nat) : MemoryCallee.Phase Nat :=
  inLoop guard (.arm [i32 guard] [] controlType phase loopTail)

private theorem opened (guard : BitVec 32) :
    CalleePath initial (inBlock guard (.body [i32 guard] [i32 0] (blockBody test))) := by
  have pending : Path ⟨initial, .producerInvoke 7⟩ :=
    ((((Relation.ReflTransGen.single (.control .resolve)).tail (.control .enter)).tail
      (.control .readLocal)).tail (.control (.openLoop 7))).tail (.control (.resolveProducer 7))
  have answered : Path ⟨initial, .test guard 88 0⟩ := pending.tail (.producerReturns rfl ⟨rfl, rfl, guard, rfl⟩)
  have loopDone : BodyPath initial (.source [i64 99, i32 guard] program.continuation) :=
    (((answered.tail (.control (.test guard 88 0))).tail (.control (.dropInput guard 88))).tail
      (.control (.loopResult guard)))
  have preparing : BodyPath initial (.invoke keep prepare [i32 guard] dispatch) :=
    loopDone.tail (.continuation (.resolve (saved := keep) (args := [i32 guard]) rfl))
  have dispatching : BodyPath initial (.source [i64 99, i32 guard, i32 0] dispatch) :=
    preparing.tail (.continuation (.returned (vs := [i32 guard, i32 0]) rfl rfl ⟨rfl, guard, rfl, rfl⟩))
  have callee : CalleePath initial (.invoke [i32 guard]) :=
    dispatching.tail (.continuation (.callIndirect (saved := keep) (args := [i32 guard]) rfl
      (.memory (callee := target) rfl rfl (show target.Allocated base from rfl) rfl)))
  have entered : CalleePath initial (.body [i32 guard] fn.initial fn.code) := callee.step .enter
  have loop : CalleePath initial (inLoop guard (.body [i32 guard] [i32 0] (loopBody test))) :=
    entered.step (.loopEnter (saved := []) (params := [i32 0]) (type := controlType) (body := loopBody test) rfl)
  exact loop.step (.loopStep rfl (.blockEnter (saved := []) (params := [i32 0]) (type := controlType) rfl))

private theorem atBranch {guard : BitVec 32} {bytes : ByteArray}
    (write : MemoryWrite.EdgeAt initial 0 (.store 0 guard) (.written bytes)) :
    CalleePath bytes (inBlock guard (.body [i32 guard] (payload ++ [i32 guard]) (test :: blockTail))) := by
  have word : CalleePath initial (inBlock guard (.body [i32 guard] [i32 0, i32 guard]
      ([.store 0, getResult, getZero, getGuard, test] ++ blockTail))) :=
    (opened guard).step (.loopStep rfl (.armStep rfl (.get (v := i32 guard) rfl)))
  have stored : CalleePath bytes (inBlock guard (.body [i32 guard] [] ([getResult, getZero, getGuard, test] ++ blockTail))) :=
    word.step (.loopStep rfl (.armStep rfl (.store (saved := []) write)))
  have first : CalleePath bytes (inBlock guard (.body [i32 guard] [i64 0] ([getZero, getGuard, test] ++ blockTail))) :=
    stored.step (.loopStep rfl (.armStep rfl (.get (v := i64 0) rfl)))
  have second : CalleePath bytes (inBlock guard (.body [i32 guard] payload ([getGuard, test] ++ blockTail))) :=
    first.step (.loopStep rfl (.armStep rfl (.get (v := i32 0) rfl)))
  exact second.step (.loopStep rfl (.armStep rfl (.get (v := i32 guard) rfl)))

private theorem pendingBlock :
    CalleePath written (inBlock 1 (.branch [i32 1] payload ⟨2⟩ calleeType.results blockTail)) :=
  (atBranch (MemoryWrite.fact_at (.write 0 1 written (by decide)))).step (.loopStep rfl (.armStep rfl
    (.brIf (stack := payload) (guard := 1) (depth := ⟨2⟩) (result := calleeType.results) (rest := blockTail))))

private theorem pendingLoop :
    CalleePath written (inLoop 1 (.branch [i32 1] payload ⟨1⟩ calleeType.results loopTail)) :=
  pendingBlock.step (.loopStep rfl (.armStep rfl (.branchLower (by decide))))

private theorem pendingFunction :
    CalleePath written (.branch [i32 1] payload ⟨0⟩ calleeType.results functionTail) :=
  pendingLoop.step (.loopStep rfl (.branchLower (by decide)))

private theorem delivered : CalleePath written (.exit [i32 1] (.values payload)) :=
  pendingFunction.step (.branchDone (scratch := []) (payload := payload) rfl)

private def nativeLoop : Wasm.Lime1.Instr := .loop (.typeIdx ⟨1⟩) (MemoryCallee.expr (loopBody test))

-- The nonzero guard leaves a pending branch under both indexed labels.
example : Steps host launch ⟨mem.store written, caller, program.functionCode 7
    (values keep ++ MemoryWrite.limeActivationCode 2 (decl.frame [i32 1]) [] []
      ([.label 1 [nativeLoop] ([.label 1 [] (values payload ++ .source (.br ⟨2⟩) ::
        MemoryCallee.code blockTail)] ++ MemoryCallee.code loopTail)] ++ MemoryCallee.code functionTail) ++
      Continuation.code observeTail)⟩ :=
  (call_run_iff (arg := 7) programChecked programContract).mpr ⟨_, pendingBlock, rfl, rfl⟩

-- The block has unwound. The loop is still live with its source restart and its tail.
example : Steps host launch ⟨mem.store written, caller, program.functionCode 7
    (values keep ++ MemoryWrite.limeActivationCode 2 (decl.frame [i32 1]) [] []
      ([.label 1 [nativeLoop] (values payload ++ .source (.br ⟨1⟩) :: MemoryCallee.code loopTail)] ++
        MemoryCallee.code functionTail) ++ Continuation.code observeTail)⟩ :=
  (call_run_iff (arg := 7) programChecked programContract).mpr ⟨_, pendingLoop, rfl, rfl⟩

-- Crossing the loop keeps the result payload and drops its restart continuation.
example : Steps host launch ⟨mem.store written, caller, program.functionCode 7
    (values keep ++ MemoryWrite.limeActivationCode 2 (decl.frame [i32 1]) [] []
      (values payload ++ .source (.br ⟨0⟩) :: MemoryCallee.code functionTail) ++ Continuation.code observeTail)⟩ :=
  (call_run_iff (arg := 7) programChecked programContract).mpr ⟨_, pendingFunction, rfl, rfl⟩

-- Function-label delivery leaves the original frame and only the ordered results.
example : Steps host launch ⟨mem.store written, caller, program.functionCode 7
    (values keep ++ [.frame 2 (decl.frame [i32 1]) (values payload)] ++ Continuation.code observeTail)⟩ :=
  (call_run_iff (arg := 7) programChecked programContract).mpr ⟨_, delivered, rfl, rfl⟩

-- Frame exit restores the suspended caller label with one copy of the host suffix.
example : Steps host launch ⟨mem.store written, caller, program.functionCode 7
    (values (keep ++ payload) ++ Continuation.code observeTail)⟩ :=
  (call_run_iff (arg := 7) programChecked programContract).mpr ⟨_, delivered.step .frameDone, rfl, rfl⟩

example {dst : Config Nat} :
    Step host (MemoryCallee.config mem (program.active 7) keep (Continuation.code observeTail)
      target written (.exit [i32 1] (.values payload))) dst ↔
    dst = ⟨mem.store written, program.active 7, values (keep ++ payload) ++ Continuation.code observeTail⟩ :=
  MemoryCallee.frame_result_iff rfl

private theorem observeReturn {bytes next : ByteArray} {vs : List Value} {answer : BitVec 32}
    (resumed : BodyPath bytes (.source (keep ++ vs) observeTail))
    (typed : observe.Arguments (keep ++ vs)) (live : mem.Live next)
    (outcome : host observe.code (mem.store bytes) (keep ++ vs) (.returned (mem.store next) (.values [i32 answer]))) :
    Steps host launch ⟨mem.store next, caller, values [i32 answer]⟩ := by
  have invoked : BodyPath bytes (.invoke [] observe (keep ++ vs) []) :=
    resumed.tail (.continuation (.resolve (saved := []) typed))
  have returned : BodyPath next (.source [i32 answer] []) :=
    invoked.tail (.continuation (.returned live rfl outcome))
  exact (call_run_iff (arg := 7) programChecked programContract).mpr
    ⟨_, (returned.tail (.continuation .labelResult)).tail (.continuation .frameDone), live, rfl⟩

example : Steps host launch ⟨mem.store afterHost, caller, values [i32 42]⟩ :=
  observeReturn (delivered.step .frameDone) rfl rfl (.inl ⟨rfl, rfl, rfl⟩)

-- Zero consumes the guard and runs all three tails. The observer sees both the final
-- bytes and the distinct pair produced by the normal function return.
example : Steps host launch ⟨mem.store afterFunction, caller, values [i32 43]⟩ := by
  have fell : CalleePath initial (inBlock 0 (.body [i32 0] payload blockTail)) :=
    (atBranch (MemoryWrite.fact_at (.write 0 0 initial (by decide)))).step (.loopStep rfl (.armStep rfl
      (.brIf (stack := payload) (guard := 0) (depth := ⟨2⟩) (result := calleeType.results) (rest := blockTail))))
  have blockWord : CalleePath initial (inBlock 0 (.body [i32 0] [i64 0, i32 0, i32 0] [.store 4])) :=
    fell.step (.loopStep rfl (.armStep rfl (.get (v := i32 0) rfl)))
  have blockStored : CalleePath afterBlock (inBlock 0 (.body [i32 0] [i64 0] [])) :=
    blockWord.step (.loopStep rfl (.armStep rfl
      (.store (saved := [i64 0]) (MemoryWrite.fact_at (.write 0 0 afterBlock (by decide))))))
  have blockDone : CalleePath afterBlock (inLoop 0 (.body [i32 0] [i64 0] loopTail)) :=
    blockStored.step (.loopStep rfl (.armStep rfl .labelDone))
  have loopAddress : CalleePath afterBlock (inLoop 0 (.body [i32 0] [i64 0, i32 0] [getZero, .store 8])) :=
    blockDone.step (.loopStep rfl (.get (v := i32 0) rfl))
  have loopWord : CalleePath afterBlock (inLoop 0 (.body [i32 0] [i64 0, i32 0, i32 0] [.store 8])) :=
    loopAddress.step (.loopStep rfl (.get (v := i32 0) rfl))
  have loopStored : CalleePath afterLoop (inLoop 0 (.body [i32 0] [i64 0] [])) :=
    loopWord.step (.loopStep rfl (.store (saved := [i64 0]) (MemoryWrite.fact_at (.write 0 0 afterLoop (by decide)))))
  have loopDone : CalleePath afterLoop (.body [i32 0] [i64 0] functionTail) := loopStored.step (.loopStep rfl .labelDone)
  have address : CalleePath afterLoop (.body [i32 0] [i64 0, i32 0] [getZero, .load 12, .store 0, getZero, .load 12]) :=
    loopDone.step (.get (v := i32 0) rfl)
  have wordAddress : CalleePath afterLoop (.body [i32 0] [i64 0, i32 0, i32 0] [.load 12, .store 0, getZero, .load 12]) :=
    address.step (.get (v := i32 0) rfl)
  have word : CalleePath afterLoop (.body [i32 0] [i64 0, i32 0, i32 7] [.store 0, getZero, .load 12]) :=
    wordAddress.step (.load (saved := [i64 0, i32 0]) (MemoryQuery.fact_at (.load 0 7 (by decide))))
  have stored : CalleePath afterFunction (.body [i32 0] [i64 0] [getZero, .load 12]) :=
    word.step (.store (saved := [i64 0]) (MemoryWrite.fact_at (.write 0 7 afterFunction (by decide))))
  have readAt : CalleePath afterFunction (.body [i32 0] [i64 0, i32 0] [.load 12]) :=
    stored.step (.get (v := i32 0) rfl)
  have result : CalleePath afterFunction (.body [i32 0] [i64 0, i32 7] []) :=
    readAt.step (.load (saved := [i64 0]) (MemoryQuery.fact_at (.load 0 7 (by decide))))
  have returned : CalleePath afterFunction (.exit [i32 0] (.values [i64 0, i32 7])) := result.step .labelDone
  exact observeReturn (returned.step .frameDone) rfl rfl (.inr ⟨rfl, rfl, rfl⟩)

end Silmaril.Wasm.Institution.Operational.HostCall.Lime1.MemoryLoopFunctionBranchExamples
