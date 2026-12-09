module

public import Silmaril.Wasm.Institution.Operational.HostCall.Lime1.Memory.Callee.Defs
import Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.Graph.Memory32.Thms
import Silmaril.Wasm.Institution.Operational.CallContinuation.OuterCall.Ranked.Graph.Thms
import Silmaril.Wasm.Institution.Operational.MemoryWrite.Thms
import Silmaril.Wasm.Institution.Operational.MemoryGrow.Thms
import Silmaril.Wasm.Institution.Operational.HostCall.Lime1.Memory.Thms

@[expose] public section

namespace Silmaril.Wasm.Institution.Operational.HostCall.Lime1.MemoryCallee.Proofs

open Execution.Runtime (Result Value)
open Wasm.Lime1.Execution
open CallContinuation.OuterCall (CallTarget Declaration)
open CallContinuation.OuterCall.Computed
open CallContinuation.OuterCall.Ranked

theorem get_typed {callee : MemoryTarget} {types : List NumType} {labels : List (List NumType)} {args stack : List Value} {i : LocalIdx}
    {ops : List Graph.Memory32.Op} (argsTyped : args.map Value.type = callee.fn.declaration.params)
    (typed : Typed callee types labels stack (.ranked (.numeric (.get i)) :: ops)) :
    ∃ v, (callee.fn.declaration.frame args).locals[i.toNat]? = some v ∧
      Typed callee types labels (stack ++ [v]) ops := by
  have locals : (callee.fn.declaration.frame args).locals.map Value.type =
      callee.fn.declaration.params ++ callee.fn.declaration.locals := by
    simp [Declaration.frame, List.map_map, Function.comp_def, Value.zero, argsTyped]
  unfold Typed at typed
  simp only [Graph.Memory32.Function.checkRegion, Graph.Memory32.Function.checkRegionOp,
    Graph.checkOp, Prefix.checkOp] at typed
  rw [← locals, List.getElem?_map] at typed
  cases found : (callee.fn.declaration.frame args).locals[i.toNat]? with
  | none => simp [found] at typed
  | some v =>
    exact ⟨v, rfl, by
      simpa [found, Typed,
        Prefix.stackTypes, List.reverse_append] using typed⟩

theorem typed_nil {callee : MemoryTarget} {types : List NumType} {labels : List (List NumType)} {stack : List Value} (typed : Typed callee types labels stack []) :
    resultTyped types (.values stack) := by
  simpa [Typed,
    Graph.Memory32.Function.checkRegion, Prefix.stackTypes, resultTyped] using typed

private theorem resume_typed {callee : MemoryTarget} {types : List NumType} {labels : List (List NumType)} {saved operands : List Value}
    {params results : List NumType} {rest : List Graph.Memory32.Op}
    (arguments : operands.map Value.type = params)
    (resume : callee.fn.checkRegion (results.reverse ++ (Prefix.stackTypes (saved ++ operands)).drop params.length) types rest labels = true)
    (vs : List Value) (typed : vs.map Value.type = results) : Typed callee types labels (saved ++ vs) rest := by
  have count : params.reverse.length = params.length := List.length_reverse
  have kept : (params.reverse ++ Prefix.stackTypes saved).drop params.length = Prefix.stackTypes saved := by
    rw [← count, List.drop_left]
  simp only [Prefix.stackTypes] at kept
  simpa only [Typed, Prefix.stackTypes, List.map_append,
    List.reverse_append, arguments, typed, kept] using resume

private theorem input_split_unique {saved params kept used : List Value} {types : List NumType}
    (split : saved ++ params = kept ++ used) (typed : params.map Value.type = types)
    (usedTyped : used.map Value.type = types) :
    saved = kept ∧ params = used := by
  apply List.append_inj' split
  simpa using congrArg List.length (typed.trans usedTyped.symm)

theorem block_typed {callee : MemoryTarget} {types : List NumType} {labels : List MemoryLabel}
    {stack : List Value} {type : ControlType} {body rest : List Graph.Memory32.Op}
    (typed : Typed callee types (targetTypes callee labels) stack (type.blockOp body :: rest)) :
    ∃ saved params, stack = saved ++ params ∧ params.map Value.type = type.signature.params ∧
      ArmReady callee types labels saved type body rest := by
  cases type with
  | unindexed result =>
    have regions := Graph.Memory32.Function.block_typed typed
    have resolved : (ControlType.unindexed result).Resolved callee := by cases result <;> rfl
    exact ⟨stack, [], (List.append_nil _).symm, rfl, resolved, regions⟩
  | indexed index signature =>
    unfold Typed at typed
    simp only [ControlType.blockOp, Graph.Memory32.Function.checkRegion, Graph.Memory32.Function.checkRegionOp,
      Bool.and_eq_true_iff, decide_eq_true_eq] at typed
    obtain ⟨⟨⟨resolved, suffix⟩, bodyTyped⟩, tailTyped⟩ := typed
    obtain ⟨saved, params, rfl, argsTyped⟩ := Graph.SuffixTyped.split suffix
    exact ⟨saved, params, rfl, argsTyped, resolved, bodyTyped, resume_typed argsTyped tailTyped⟩

theorem if_typed {callee : MemoryTarget} {types : List NumType} {labels : List MemoryLabel}
    {stack : List Value} {type : ControlType} {left right rest : List Graph.Memory32.Op}
    (typed : Typed callee types (targetTypes callee labels) stack (type.ifOp left right :: rest)) :
    ∃ (saved params : List Value) (guard : BitVec 32),
      stack = (saved ++ params) ++ [Value.int .i32 guard] ∧ params.map Value.type = type.signature.params ∧
      ArmReady callee types labels saved type left rest ∧ ArmReady callee types labels saved type right rest := by
  cases type with
  | unindexed result =>
    obtain ⟨saved, guard, split, leftTyped, rightTyped, resume⟩ := Graph.Memory32.Function.if_typed typed
    have resolved : (ControlType.unindexed result).Resolved callee := by cases result <;> rfl
    exact ⟨saved, [], guard, by simpa only [List.append_nil] using split, rfl,
      ⟨resolved, leftTyped, resume⟩, ⟨resolved, rightTyped, resume⟩⟩
  | indexed index signature =>
    obtain ⟨stack, guard, rfl, checks⟩ := Graph.Memory32.split_i32 typed
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at checks
    obtain ⟨⟨⟨⟨resolved, suffix⟩, leftTyped⟩, rightTyped⟩, tailTyped⟩ := checks
    obtain ⟨saved, params, rfl, argsTyped⟩ := Graph.SuffixTyped.split suffix
    have resume := resume_typed argsTyped tailTyped
    exact ⟨saved, params, guard, rfl, argsTyped, ⟨resolved, leftTyped, resume⟩, ⟨resolved, rightTyped, resume⟩⟩

private theorem arm_ready_enter {H : Type} {base : Store H} {mem : Memory32 base} {host : HostSemantics H}
    {site : IndirectSite} {callee : MemoryTarget} {scope : Scope} {types : List NumType} {labels : List MemoryLabel}
    {args saved params : List Value} {type : ControlType} {body rest : List Graph.Memory32.Op}
    (argsTyped : args.map Value.type = callee.fn.declaration.params)
    (paramsTyped : params.map Value.type = type.signature.params)
    (bodySupported : body.all (MemoryTarget.supportedOpAt mem.extent.growthEnabled (true :: exitLabels labels)) = true)
    (bodySource : FromCode callee body)
    (tailSupported : rest.all (MemoryTarget.supportedOpAt mem.extent.growthEnabled (exitLabels labels)) = true)
    (tailSource : FromCode callee rest)
    (region : ArmReady callee types labels saved type body rest) :
    ReadyAt mem host site callee scope types labels (.arm args saved type (.body args params body) rest) := by
  have bodyTyped : Typed callee type.signature.results (type.signature.results :: targetTypes callee labels) params body := by
    simpa only [Typed, Prefix.stackTypes, paramsTyped] using region.2.1
  exact ⟨argsTyped, rfl, ⟨argsTyped, bodySupported, bodyTyped, bodySource⟩, tailSupported, tailSource, region.2.2⟩

theorem loop_typed {callee : MemoryTarget} {types : List NumType} {labels : List MemoryLabel}
    {stack : List Value} {type : ControlType} {body rest : List Graph.Memory32.Op}
    (typed : Typed callee types (targetTypes callee labels) stack (type.loopOp body :: rest)) :
    ∃ saved params, stack = saved ++ params ∧ params.map Value.type = type.signature.params ∧
      LoopReady callee types labels saved type body rest := by
  cases type with
  | unindexed result =>
    have regions := Graph.Memory32.Function.loop_typed typed
    have resolved : (ControlType.unindexed result).Resolved callee := by cases result <;> rfl
    exact ⟨stack, [], (List.append_nil _).symm, rfl, resolved, regions⟩
  | indexed index signature =>
    unfold Typed at typed
    simp only [ControlType.loopOp, Graph.Memory32.Function.checkRegion, Graph.Memory32.Function.checkRegionOp,
      Bool.and_eq_true_iff, decide_eq_true_eq] at typed
    obtain ⟨⟨⟨resolved, suffix⟩, bodyTyped⟩, tailTyped⟩ := typed
    obtain ⟨saved, params, rfl, argsTyped⟩ := Graph.SuffixTyped.split suffix
    exact ⟨saved, params, rfl, argsTyped, resolved, bodyTyped, resume_typed argsTyped tailTyped⟩

private theorem loop_reentry_typed {callee : MemoryTarget} {types : List NumType} {labels : List MemoryLabel}
    {saved params : List Value} {type : ControlType} {body rest : List Graph.Memory32.Op}
    (argsTyped : params.map Value.type = type.signature.params)
    (ready : LoopReady callee types labels saved type body rest) :
    Typed callee types (targetTypes callee labels) (saved ++ params) (type.loopOp body :: rest) := by
  obtain ⟨resolved, bodyTyped, resume⟩ := ready
  have valuesTyped (ts : List NumType) : (ts.map Value.zero).map Value.type = ts := by
    simp [List.map_map, Function.comp_def, Value.zero]
  have tail (results : List NumType) (same : results = type.signature.results) :
      callee.fn.checkRegion (results.reverse ++ Prefix.stackTypes saved) types rest
        (targetTypes callee labels) = true := by
    have typed := resume (results.map Value.zero) ((valuesTyped _).trans same)
    simpa only [Typed, Prefix.stackTypes, List.map_append, List.reverse_append, valuesTyped] using typed
  cases type with
  | unindexed result =>
    simp only [ControlType.signature] at argsTyped
    have nil : params = [] := List.map_eq_nil_iff.mp argsTyped
    subst params
    exact Bool.and_eq_true_iff.mpr ⟨bodyTyped, by simpa only [List.append_nil] using tail result.toList rfl⟩
  | indexed index signature =>
    have count : signature.params.reverse.length = signature.params.length := List.length_reverse
    have takes : (signature.params.reverse ++ Prefix.stackTypes saved).take signature.params.length =
        signature.params.reverse := by rw [← count, List.take_left]
    have drops : (signature.params.reverse ++ Prefix.stackTypes saved).drop signature.params.length =
        Prefix.stackTypes saved := by rw [← count, List.drop_left]
    change callee.fn.declaration.module.types[index.toNat]? = some signature at resolved
    simp only [Typed, ControlType.loopOp, Prefix.stackTypes, List.map_append, List.reverse_append, argsTyped]
    change (decide (callee.fn.declaration.module.types[index.toNat]? = some signature ∧
        (signature.params.reverse ++ Prefix.stackTypes saved).take signature.params.length = signature.params.reverse) &&
      callee.fn.checkRegion signature.params.reverse signature.results body
        (signature.params :: targetTypes callee labels) &&
      callee.fn.checkRegion (signature.results.reverse ++ (signature.params.reverse ++ Prefix.stackTypes saved).drop
        signature.params.length) types rest (targetTypes callee labels)) = true
    change callee.fn.checkRegion signature.params.reverse signature.results body
      (signature.params :: targetTypes callee labels) = true at bodyTyped
    simp only [resolved, takes, drops, true_and, decide_true, Bool.true_and, bodyTyped, tail signature.results rfl]

theorem call_typed {callee : MemoryTarget} {types : List NumType} {labels : List (List NumType)} {stack : List Value} {target : CallTarget}
    {ops : List Graph.Memory32.Op} (typed : Typed callee types labels stack (.ranked (.call target) :: ops)) :
    ∃ saved operands, stack = saved ++ operands ∧ operands.map Value.type = target.declaration.params ∧
      target ∈ callee.fn.targets ∧
      ∀ vs : List Value, vs.map Value.type = target.declaration.results → Typed callee types labels (saved ++ vs) ops := by
  change (decide (target ∈ callee.fn.targets ∧
    (Prefix.stackTypes stack).take target.declaration.params.length = target.declaration.params.reverse) &&
    callee.fn.checkRegion (target.declaration.results.reverse ++
      (Prefix.stackTypes stack).drop target.declaration.params.length) types ops labels) = true at typed
  obtain ⟨guard, resume⟩ := Bool.and_eq_true_iff.mp typed
  obtain ⟨used, suffix⟩ := of_decide_eq_true guard
  obtain ⟨saved, operands, rfl, arguments⟩ := Graph.SuffixTyped.split suffix
  exact ⟨saved, operands, rfl, arguments, used, resume_typed arguments resume⟩

private theorem direct_resume {callee : MemoryTarget} {types : List NumType} {labels : List (List NumType)} {saved operands : List Value} {target : CallTarget}
    {rest : List Graph.Memory32.Op} (typed : operands.map Value.type = target.declaration.params)
    (checked : Typed callee types labels (saved ++ operands) (.ranked (.call target) :: rest)) :
    ∀ vs : List Value, vs.map Value.type = target.declaration.results → Typed callee types labels (saved ++ vs) rest := by
  obtain ⟨kept, used, split, usedTyped, _, resume⟩ := call_typed checked
  have count : used.length = operands.length := by
    simpa using congrArg List.length (usedTyped.trans typed.symm)
  obtain ⟨rfl, _⟩ := List.append_inj' split count.symm
  exact resume

theorem indirect_typed {callee : MemoryTarget} {types : List NumType} {labels : List (List NumType)} {stack : List Value} {index : TypeIdx}
    {signature : Wasm.V1.FuncType} {rest : List Graph.Memory32.Op}
    (typed : Typed callee types labels stack (.callIndirect index signature :: rest)) :
    ∃ (saved operands : List Value) (selector : BitVec 32), stack = (saved ++ operands) ++ [Value.int .i32 selector] ∧
      operands.map Value.type = signature.params ∧
      ∀ vs : List Value, vs.map Value.type = signature.results → Typed callee types labels (saved ++ vs) rest := by
  obtain ⟨stack, selector, rfl, suffix, resume⟩ := Graph.Memory32.Function.indirect_typed typed
  obtain ⟨saved, operands, rfl, arguments⟩ := Graph.SuffixTyped.split suffix
  exact ⟨saved, operands, selector, rfl, arguments, resume_typed arguments resume⟩

private theorem indirect_resume {callee : MemoryTarget} {types : List NumType} {labels : List (List NumType)} {saved operands : List Value} {index : TypeIdx}
    {signature : Wasm.V1.FuncType} {selector : BitVec 32} {rest : List Graph.Memory32.Op}
    (typed : operands.map Value.type = signature.params)
    (checked : Typed callee types labels ((saved ++ operands) ++ [Value.int .i32 selector])
      (.callIndirect index signature :: rest)) :
    ∀ vs : List Value, vs.map Value.type = signature.results → Typed callee types labels (saved ++ vs) rest := by
  obtain ⟨kept, used, _, split, usedTyped, resume⟩ := indirect_typed checked
  obtain ⟨split, _⟩ := List.append_inj' split (by simp)
  have count : used.length = operands.length := by
    simpa using congrArg List.length (usedTyped.trans typed.symm)
  obtain ⟨rfl, _⟩ := List.append_inj' split count.symm
  exact resume

theorem after_child_render {H : Type} (scope : Scope) (arity : Nat) (parent child : MemoryTarget) (args saved : List Value)
    (rest : List Graph.Memory32.Op) (phase : Phase H) :
    renderUnder parent arity true scope (afterChild args saved child rest phase) =
      [.frame arity (parent.fn.declaration.frame args)
        [.label (scope.branchArity arity) scope.continuation (values saved ++ render child phase ++ code rest)]] := by
  cases phase <;> try rfl
  case done out =>
    cases out <;>
      simp [afterChild, renderUnder, frameCode, result, values_append, List.append_assoc]

private theorem tail_supported {enabled : Bool} {scopes : List Bool} {op : Graph.Memory32.Op} {ops : List Graph.Memory32.Op}
    (checked : (op :: ops).all (MemoryTarget.supportedOpAt enabled scopes) = true) :
    ops.all (MemoryTarget.supportedOpAt enabled scopes) = true := by
  exact List.all_eq_true.mpr (fun a member => List.all_eq_true.mp checked a (List.mem_cons_of_mem _ member))

private theorem supportedCode_eq_all (enabled : Bool) (scopes : List Bool) (ops : List Graph.Memory32.Op) :
    MemoryTarget.supportedCodeAt enabled scopes ops = ops.all (MemoryTarget.supportedOpAt enabled scopes) := by
  induction ops <;> simp [MemoryTarget.supportedCodeAt, *]

theorem source_head (op : Graph.Memory32.Op) (rest : List Graph.Memory32.Op) :
    op ∈ MemoryTarget.sourceOps (op :: rest) := by simp [MemoryTarget.sourceOps]

private theorem tail_fromCode {callee : MemoryTarget} {op : Graph.Memory32.Op} {ops : List Graph.Memory32.Op}
    (linked : FromCode callee (op :: ops)) : FromCode callee ops :=
  fun _ member => linked (by simp [MemoryTarget.sourceOps, member])

inductive LabelSuccessor {H : Type} (args : List Value) : Phase H → Prop where
  | active {phase} (inside : InLabel args phase) : LabelSuccessor args phase
  | exit (out : Result) : LabelSuccessor args (.exit args out)
  | restart (payload : List Value) : LabelSuccessor args (.restart args payload)
  | lowered (stack : List Value) (depth : LabelIdx) (result : List NumType) :
      LabelSuccessor args (.lowered args stack depth result)

theorem inLabel_next {H : Type} {base : Store H} {mem : Memory32 base} {host : HostSemantics H} {site : IndirectSite}
    {scope : Scope} {callee : MemoryTarget} {bytes written : ByteArray} {args : List Value} {phase next : Phase H}
    (entered : InLabel args phase) (move : EdgeIn mem host site scope callee bytes phase written next) :
    LabelSuccessor args next := by
  cases move <;> simp only [InLabel] at entered <;> try exact .active entered
  case brIf =>
    unfold afterBrIf
    split <;> exact .active entered
  case branchLower => cases entered; exact .lowered ..
  case loopRestart => cases entered; exact .restart _
  case branchDone => cases entered; exact .exit _
  case labelDone => cases entered; exact .exit _
  case labelTrap => cases entered; exact .exit _
  case child =>
    rename_i next rest move
    cases next with
    | done out => cases out <;> exact .active entered
    | _ => exact .active entered
  case armStep =>
    rename_i next rest active move
    cases next with
    | exit _ out => cases out <;> exact .active entered
    | _ => exact .active entered

  case loopStep =>
    rename_i next rest active move
    cases next with
    | exit _ out => cases out <;> exact .active entered
    | _ => exact .active entered

theorem branch_result {types result : List NumType} {labels : List (List NumType)}
    {stack : List Value} (head : labels[0]? = some types)
    (typed : BranchTyped labels ⟨0⟩ result stack) : result = types :=
  Option.some.inj (typed.1.symm.trans head)

private theorem branch_lower {labels : List (List NumType)} {depth : LabelIdx}
    {result : List NumType} {stack : List Value} (positive : 0 < depth.toNat)
    (typed : BranchTyped labels depth result stack) :
    BranchTyped labels.tail (lowerLabel depth) result stack := by
  refine ⟨?_, typed.2⟩
  cases labels with
  | nil => cases typed.1
  | cons label labels =>
    cases depthEq : depth.toNat with
    | zero => omega
    | succ index =>
      have lowered : (lowerLabel depth).toNat = index := by
        change depth.toNat - 1 = index
        omega
      simpa only [depthEq, lowered, List.tail_cons, List.getElem?_cons_succ] using typed.1

private theorem branch_prepend {labels : List (List NumType)} {depth : LabelIdx}
    {result : List NumType} {stack : List Value} (saved : List Value)
    (typed : BranchTyped labels depth result stack) :
    BranchTyped labels depth result (saved ++ stack) := by
  refine ⟨typed.1, ?_⟩
  obtain ⟨scratch, payload, rfl, signature⟩ := Graph.SuffixTyped.split typed.2
  have count : result.reverse.length = result.length := List.length_reverse
  simp only [Graph.SuffixTyped, Prefix.stackTypes, List.map_append, List.reverse_append, signature, List.append_assoc]
  rw [← count, List.take_left]

theorem ready_step_at {H : Type} {base : Store H} {mem : Memory32 base} {scope : Scope} {callee : MemoryTarget}
    {host : HostSemantics H} {site : IndirectSite} {bytes written : ByteArray} {phase next : Phase H}
    (linked : site.MemoryLinked mem host .recursive) (registered : site.memoryLookup callee.address = some callee.fn)
    (move : EdgeIn mem host site scope callee bytes phase written next)
    {types : List NumType} {labels : List MemoryLabel}
    (label : (targetTypes callee labels)[0]? = some (scope.branchTypes types))
    (ready : ReadyAt mem host site callee scope types labels phase) : ReadyAt mem host site callee scope types labels next := by
  induction move generalizing types labels with
  | enter =>
    have checked := linked.checked _ registered
    obtain ⟨arguments, rfl, rfl, _⟩ := ready
    exact ⟨arguments, checked.supported, checked.body, fun _ member => member⟩
  | get found =>
    obtain ⟨v, lookup, typed⟩ := get_typed ready.1 ready.2.2.1
    rw [found] at lookup
    cases lookup
    exact ⟨ready.1, tail_supported ready.2.1, typed, tail_fromCode ready.2.2.2⟩
  | load _ =>
    obtain ⟨kept, address, split, typed⟩ := Graph.Memory32.Function.region_load_typed ready.2.2.1
    obtain ⟨rfl, _⟩ := List.append_inj' split rfl
    exact ⟨ready.1, tail_supported ready.2.1, typed _, tail_fromCode ready.2.2.2⟩
  | store _ =>
    obtain ⟨kept, address, operand, split, typed⟩ := Graph.Memory32.Function.region_store_typed ready.2.2.1
    obtain ⟨rfl, _⟩ := List.append_inj' split rfl
    exact ⟨ready.1, tail_supported ready.2.1, typed, tail_fromCode ready.2.2.2⟩
  | size =>
    exact ⟨ready.1, tail_supported ready.2.1, Graph.Memory32.Function.region_size_typed ready.2.2.1 _,
      tail_fromCode ready.2.2.2⟩
  | grow _ _ | growFail =>
    obtain ⟨kept, delta, split, typed⟩ := Graph.Memory32.Function.region_grow_typed ready.2.2.1
    obtain ⟨rfl, _⟩ := List.append_inj' split rfl
    exact ⟨ready.1, tail_supported ready.2.1, typed _, tail_fromCode ready.2.2.2⟩
  | @call scope callee child bytes args saved operands target rest link typed =>
    have resume := direct_resume typed ready.2.2.1
    refine ⟨ready.1, link.registered, link.allocated, by simp, ?_,
      tail_supported ready.2.1, (tail_fromCode ready.2.2.2), ?_⟩
    · exact ⟨by simpa only [link.declaration] using typed, rfl, rfl, rfl⟩
    · simpa only [link.declaration] using resume
  | callHost link typed =>
    exact ⟨ready.1, link.allocated, typed, link.contract, tail_supported ready.2.1,
      (tail_fromCode ready.2.2.2), direct_resume typed ready.2.2.1⟩
  | @callIndirect scope callee child bytes args saved operands index signature selector rest lookup typed =>
    have resume := indirect_resume typed ready.2.2.1
    cases lookup with
    | memory _ found allocated signatureEq =>
      have params := congrArg (fun (ty : Wasm.Lime1.FuncType) => ty.params) signatureEq
      have results := congrArg (fun (ty : Wasm.Lime1.FuncType) => ty.results) signatureEq
      refine ⟨ready.1, found, allocated, by simp, ?_, tail_supported ready.2.1,
        (tail_fromCode ready.2.2.2), ?_⟩
      · exact ⟨typed.trans params.symm, rfl, rfl, rfl⟩
      · exact fun vs typed => resume vs (typed.trans results)
  | @callIndirectHost scope callee target bytes args saved operands index signature selector rest lookup typed =>
    have resume := indirect_resume typed ready.2.2.1
    cases lookup with
    | @host address hostCode entry allocated =>
      have link := linked.indirect callee registered index signature (ready.2.2.2 (source_head _ _))
      obtain ⟨fn, found, contract⟩ := link.entries address (List.mem_of_getElem? entry)
      change base.funcs[address.value]? = some (.host ⟨signature.params, signature.results⟩ hostCode)
        at allocated
      rw [allocated] at found
      cases found
      exact ⟨ready.1, allocated, typed, contract rfl, tail_supported ready.2.1,
        (tail_fromCode ready.2.2.2), resume⟩
  | hostReturned _ typed _ =>
    obtain ⟨argsTyped, _, _, _, supported, inCode, resume⟩ := ready
    exact ⟨argsTyped, supported, resume _ typed, inCode⟩
  | hostTrapped => exact ready.1
  | hostDiverged => exact ready
  | @brIf scope callee bytes args stack depth result rest guard =>
    obtain ⟨kept, condition, split, target, payload, resume⟩ :=
      Graph.Memory32.Function.br_if_typed ready.2.2.1
    obtain ⟨rfl, _⟩ := List.append_inj' split (by simp)
    unfold afterBrIf
    split
    · exact ⟨ready.1, tail_supported ready.2.1, resume, tail_fromCode ready.2.2.2⟩
    · exact ⟨ready.1, target, payload⟩
  | branchDone typed => exact ⟨ready.1, typed.trans (branch_result label ready.2)⟩
  | branchLower positive => exact ⟨ready.1, branch_lower positive ready.2⟩
  | @ifSelect scope callee bytes args stack type left right rest guard =>
    obtain ⟨saved, params, condition, split, argsTyped, leftTyped, rightTyped⟩ := if_typed ready.2.2.1
    obtain ⟨rfl, _⟩ := List.append_inj' split (by simp)
    have supported := List.all_eq_true.mp ready.2.1 (type.ifOp left right) (List.mem_cons_self ..)
    have arms : MemoryTarget.supportedCodeAt mem.extent.growthEnabled (true :: exitLabels labels) left = true ∧
        MemoryTarget.supportedCodeAt mem.extent.growthEnabled (true :: exitLabels labels) right = true := by
      cases type with
      | unindexed => exact Bool.and_eq_true_iff.mp supported
      | indexed => exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp supported).2
    have leftSource : FromCode callee left := by
      cases type <;>
        exact fun _ member => ready.2.2.2 (by simp [ControlType.ifOp, MemoryTarget.sourceOps, MemoryTarget.descendants, member])
    have rightSource : FromCode callee right := by
      cases type <;>
        exact fun _ member => ready.2.2.2 (by simp [ControlType.ifOp, MemoryTarget.sourceOps, MemoryTarget.descendants, member])
    change ReadyAt mem host site callee scope types labels
      (.ifBlock args (saved ++ params) type (selectArm guard left right) rest)
    by_cases zero : guard = (0 : BitVec 32)
    · rw [show selectArm guard left right = right from ite_eq_left zero]
      exact ⟨ready.1, supportedCode_eq_all _ _ _ ▸ arms.2, rightSource,
        tail_supported ready.2.1, tail_fromCode ready.2.2.2, saved, params, rfl, argsTyped, rightTyped⟩
    · rw [show selectArm guard left right = left from ite_eq_right zero]
      exact ⟨ready.1, supportedCode_eq_all _ _ _ ▸ arms.1, leftSource,
        tail_supported ready.2.1, tail_fromCode ready.2.2.2, saved, params, rfl, argsTyped, leftTyped⟩
  | @ifEnter scope callee bytes args saved params type arm rest typed =>
    obtain ⟨argsTyped, supported, armSource, tailSupported, tailSource, kept, used, split, usedTyped, region⟩ := ready
    obtain ⟨rfl, rfl⟩ := input_split_unique split typed usedTyped
    exact arm_ready_enter argsTyped typed supported armSource tailSupported tailSource region
  | @blockEnter scope callee bytes args saved params type body rest typed =>
    obtain ⟨kept, used, split, usedTyped, region⟩ := block_typed ready.2.2.1
    obtain ⟨rfl, rfl⟩ := input_split_unique split typed usedTyped
    have supported := List.all_eq_true.mp ready.2.1 (type.blockOp body) (List.mem_cons_self ..)
    have bodySupported : MemoryTarget.supportedCodeAt mem.extent.growthEnabled (true :: exitLabels labels) body = true := by
      cases type with
      | unindexed => contradiction
      | indexed => exact (Bool.and_eq_true_iff.mp supported).2
    have bodySource : FromCode callee body := by
      cases type with
      | unindexed => contradiction
      | indexed =>
        exact fun _ member => ready.2.2.2 (by simp [ControlType.blockOp, MemoryTarget.sourceOps, MemoryTarget.descendants, member])
    exact arm_ready_enter ready.1 typed (supportedCode_eq_all _ _ _ ▸ bodySupported) bodySource
      (tail_supported ready.2.1) (tail_fromCode ready.2.2.2) region
  | @armStep scope callee bytes written args saved type phase next rest entered move ih =>
    obtain ⟨argsTyped, _, active, supported, inCode, resume⟩ := ready
    have advanced := ih registered rfl active
    cases inLabel_next entered move with
    | active inside =>
      cases next <;> first
        | exact ⟨argsTyped, inside, advanced, supported, inCode, resume⟩
        | change False at inside
          exact inside.elim
    | exit out =>
      cases out with
      | values vs => exact ⟨argsTyped, supported, resume vs advanced.2, inCode⟩
      | trap => exact argsTyped
    | lowered operands depth declared =>
      exact ⟨argsTyped, branch_prepend saved advanced.2⟩
    | restart => exact advanced.2.elim
  | @loopEnter scope callee bytes args saved params type body rest typed =>
    obtain ⟨kept, used, split, usedTyped, regions⟩ := loop_typed ready.2.2.1
    obtain ⟨rfl, rfl⟩ := input_split_unique split typed usedTyped
    have supported := List.all_eq_true.mp ready.2.1 (type.loopOp body) (List.mem_cons_self ..)
    have inBody : FromCode callee body := by
      cases type <;>
        exact fun _ member => ready.2.2.2 (by simp [ControlType.loopOp, MemoryTarget.sourceOps, MemoryTarget.descendants, member])
    have bodySupported : MemoryTarget.supportedCodeAt mem.extent.growthEnabled (false :: exitLabels labels) body = true := by
      cases type with
      | unindexed => exact supported
      | indexed => exact (Bool.and_eq_true_iff.mp supported).2
    have bodyTyped : Typed callee type.signature.results
        (type.signature.params :: targetTypes callee labels) params body := by
      simpa only [Typed, Prefix.stackTypes, typed] using regions.2.1
    exact ⟨ready.1, rfl, ⟨ready.1, supportedCode_eq_all _ _ _ ▸ bodySupported, bodyTyped, inBody⟩,
      ready.2.1, regions, ready.2.2.2⟩
  | loopRestart typed => exact ⟨ready.1, typed⟩
  | @loopStep scope callee bytes written args saved type body phase next rest entered move ih =>
    obtain ⟨argsTyped, _, active, supported, regions, inCode⟩ := ready
    have advanced := ih registered rfl active
    cases inLabel_next entered move with
    | active inside =>
      cases next <;> first
        | exact ⟨argsTyped, inside, advanced, supported, regions, inCode⟩
        | change False at inside
          exact inside.elim
    | exit out =>
      cases out with
      | values vs =>
        exact ⟨argsTyped, tail_supported supported, regions.2.2 vs advanced.2, tail_fromCode inCode⟩
      | trap => exact argsTyped
    | lowered operands depth declared =>
      exact ⟨argsTyped, branch_prepend saved advanced.2⟩
    | restart payload => exact ⟨argsTyped, supported, loop_reentry_typed advanced.2 regions, inCode⟩
  | @child scope callee child bytes written args saved phase next rest move ih =>
    obtain ⟨argsTyped, found, allocated, _, childReady, supported, inCode, resume⟩ := ready
    have after := ih found rfl childReady
    cases next <;> try exact ⟨argsTyped, found, allocated, by simp, after, supported, inCode, resume⟩
    case done out =>
      cases out with
      | trap => exact argsTyped
      | values vs => exact ⟨argsTyped, supported, resume vs after, inCode⟩
  | loadTrap | storeTrap | indirectTrap => exact ready.1
  | erase => exact ready
  | labelDone => exact ⟨ready.1, typed_nil ready.2.2.1⟩
  | labelTrap => exact ⟨ready, trivial⟩
  | frameDone => exact ready.2

theorem live_step {H : Type} {base : Store H} {mem : Memory32 base} {scope : Scope} {callee : MemoryTarget}
    {host : HostSemantics H} {site : IndirectSite} {bytes written : ByteArray} {phase next : Phase H}
    (move : EdgeIn mem host site scope callee bytes phase written next) (live : mem.Live bytes) : mem.Live written := by
  induction move with
  | child _ ih | armStep _ _ ih | loopStep _ _ ih => exact ih live
  | hostReturned nextLive _ _ | hostTrapped nextLive _ => exact nextLive
  | store write => exact mem.live_same_size live (MemoryWrite.closed_at write)
  | grow enabled edge => exact mem.live_grow enabled live edge
  | _ => exact live

theorem extent_mono {H : Type} {base : Store H} {mem : Memory32 base} {scope : Scope} {callee : MemoryTarget}
    {site : IndirectSite} {bytes written : ByteArray} {phase next : Phase H}
    (move : EdgeIn mem Execution.Runtime.noHostCalls site scope callee bytes phase written next) : bytes.size ≤ written.size := by
  induction move with
  | child _ ih | armStep _ _ ih | loopStep _ _ ih => exact ih
  | hostReturned _ _ answer | hostTrapped _ answer => exact answer.elim
  | store write => exact Nat.le_of_eq (MemoryWrite.closed_at write).symm
  | grow _ edge =>
    rw [MemoryGrow.grown_bytes edge]
    simp only [Memory32.current, ByteArray.size_append]
    exact Nat.le_add_right _ _
  | _ => exact Nat.le_refl _

end Silmaril.Wasm.Institution.Operational.HostCall.Lime1.MemoryCallee.Proofs
