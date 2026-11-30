module

import all InstanceReplay
meta import all InstanceReplay
import Silmaril.Logic.Temporal.TLA.DataElab.Temporal.Predecessor.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.NamedFunctions.Source.Thms
import all Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.Defs
import Silmaril.Logic.Temporal.TLA.DataElab.WriteThroughCache.Thms
import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Thms
import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.RecordSet.Thms
import all Silmaril.Logic.Temporal.TLA.Resolution.Names

open Silmaril.Logic.Temporal.TLA Resolution DataElab Temporal Data.Tagged
open Lean

private noncomputable def refinementStatement : CacheForm := by_elab
  let some dir ← IO.getEnv "SILMARIL_TLA_MEMORY_FIXTURES"
    | throwError "the pinned WriteThroughCache fixture directory is required"
  let registry ← cacheGraph dir
  let root := WriteThroughCache.moduleId
  let site : Site := ⟨root, [.unit 20]⟩
  let call := (site.child .body).child (.operand 1)
  let some (plan, member) := (registry.moduleAt root).bind (·.referenceAt call.path) |>.bind
      (fun ref => registry.instanceMemberAt ref.target)
    | throwError "missing the original LM!Spec instance reference"
  unless plan.site == ⟨root, [.unit 19]⟩ && plan.target == "Memory" && plan.parameters.isEmpty &&
      member.home == .declared ⟨"Memory", [.unit 1]⟩ && member.argumentCounts == [0, 0] do
    throwError "unexpected LM!Spec instance origin"
  let checked ← Lean.ofExcept ((lowerStatementWithPredecessor registry [] signature 96 site).mapError reprStr)
  quoteForm Lean.toExpr (Lean.mkConst ``CacheSignature) checked.form

-- The checked equations can be used directly when interpreting the full source
-- statement. This also checks every captured declaration, slot and prime in
-- LM!Spec against the already proved Memory.Spec equation.
private theorem refinement_statement_denotation (policy : Tagged.Policy)
    (invalid : Tagged.CollectionPolicy) (seq : SequencePolicy)
    (external : ExternalInterpretation V signature) (ρ : RigidEnv V) :
    refinementStatement.toFormula (cacheInterpretation policy invalid seq external) ρ =
      (cacheSpec.toFormula (cacheInterpretation policy invalid seq external) ρ).imp
        (memorySpec.toFormula (interpretation policy invalid external) ρ) :=
  rfl

open Classical in
private noncomputable def collapse (ctl : V) : V :=
  if ctl = .string "waiting" then .string "busy" else ctl

private noncomputable def abstractControl (graph : Unspecified) (processes : SetData.{0}) (ctl : V) : V :=
  .function (Graph.ofFn processes fun p => collapse (ctl.apply graph p))

private theorem abstract_control_at (graph : Unspecified) {processes : SetData.{0}} (ctl : V)
    {p : V} (hp : processes.mem p) :
    (abstractControl graph processes ctl).apply graph p = collapse (ctl.apply graph p) :=
  Value.apply_function _ (Graph.relates_ofFn.mpr ⟨hp, rfl⟩)

private theorem abstract_control_init (graph : Unspecified) (processes : SetData.{0}) :
    abstractControl graph processes (.function (Graph.ofFn processes fun _ => .string "rdy")) =
      .function (Graph.ofFn processes fun _ => .string "rdy") := by
  apply congrArg Value.function
  apply Graph.ext_of_domain_lookup (by simp)
  intro p hp
  rw [Graph.domain_ofFn] at hp
  rw [Graph.lookup_ofFn hp, Graph.lookup_ofFn hp,
    Value.apply_function _ (Graph.relates_ofFn.mpr ⟨hp, rfl⟩)]
  simp [collapse, Value.string_injective.eq_iff]

open Classical in
private theorem abstract_control_update (graph : Unspecified) {processes : SetData.{0}}
    {ctl p : V} (next : V) (typed : (processes.functionSet cacheControlStates).mem ctl)
    (hp : processes.mem p) :
    abstractControl graph processes (ctl.update graph p next) =
      (abstractControl graph processes ctl).update graph p (collapse next) := by
  unfold abstractControl
  rw [Value.update_function]
  apply congrArg Value.function
  apply Graph.ext_of_domain_lookup (by simp)
  intro q hq
  rw [Graph.domain_ofFn] at hq
  rw [Graph.lookup_ofFn hq, apply_update_of_typed_function graph typed hp hq]
  by_cases eq : q = p
  · subst q
    rw [ite_eq_left rfl, Graph.lookup_update (by simpa only [Graph.domain_ofFn] using hp)]
  · rw [ite_eq_right eq, Graph.lookup_update_other eq, Graph.lookup_ofFn hq]

private theorem abstract_control_wait (graph : Unspecified) {processes : SetData.{0}} {ctl p : V}
    (typed : (processes.functionSet cacheControlStates).mem ctl) (hp : processes.mem p)
    (busy : ctl.apply graph p = .string "busy") :
    abstractControl graph processes (ctl.update graph p (.string "waiting")) =
      abstractControl graph processes ctl := by
  rw [abstract_control_update graph _ typed hp]
  unfold abstractControl
  rw [Value.update_function]
  apply congrArg Value.function
  apply Graph.ext_of_domain_lookup (by simp)
  intro q hq
  rw [Graph.domain_update, Graph.domain_ofFn] at hq
  by_cases eq : q = p
  · subst q
    rw [Graph.lookup_update (by simpa only [Graph.domain_ofFn] using hp), Graph.lookup_ofFn hp, busy]
    simp [collapse, Value.string_injective.eq_iff]
  · exact Graph.lookup_update_other eq

private noncomputable def refinementWitness (graph : Unspecified) (processes : SetData.{0})
    (s : S) (entries : List V) : MemoryState :=
  (((s, NamedFunctions.vmem graph (s (cacheCoordinate 0)) entries),
    abstractControl graph processes (s (cacheCoordinate 1))), s (cacheCoordinate 2))

@[simp] private theorem witness_mem (graph : Unspecified) (processes : SetData.{0}) (s : S)
    (entries : List V) :
    readMemory (refinementWitness graph processes s entries) (memoryCoordinate 0) =
      NamedFunctions.vmem graph (s (cacheCoordinate 0)) entries := by
  simp [readMemory, extendState, memoryCoordinate, refinementWitness]

@[simp] private theorem witness_ctl (graph : Unspecified) (processes : SetData.{0}) (s : S)
    (entries : List V) :
    readMemory (refinementWitness graph processes s entries) (memoryCoordinate 1) =
      abstractControl graph processes (s (cacheCoordinate 1)) := by
  simp [readMemory, extendState, memoryCoordinate, refinementWitness]

@[simp] private theorem witness_buf (graph : Unspecified) (processes : SetData.{0}) (s : S)
    (entries : List V) :
    readMemory (refinementWitness graph processes s entries) (memoryCoordinate 2) =
      s (cacheCoordinate 2) := by
  simp [readMemory, extendState, refinementWitness]

@[simp] private theorem witness_interface (graph : Unspecified) (processes : SetData.{0}) (s : S)
    (entries : List V) : readMemory (refinementWitness graph processes s entries) memInt = s memInt := by
  simp [readMemory, extendState, memoryCoordinate, memInt, refinementWitness]

private theorem refinement_initial (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (ρ : RigidEnv V) (processes : SetData.{0}) {s : S} {entries : List V}
    (proc : ρ (interfaceConstant 3) = .set processes)
    (before : cacheInitialized policy invalid ρ s)
    (queue : s (cacheCoordinate 4) = .tuple entries) :
    memoryInitialized memoryCoordinate policy invalid ρ
      (readMemory (refinementWitness policy.numeric processes s entries)) := by
  obtain ⟨⟨mem, ctl, buf, interface⟩, _, empty⟩ := before
  have eq := Value.tuple_injective (queue.symm.trans empty)
  subst entries
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [witness_mem, NamedFunctions.vmem_nil] using mem
  · rw [witness_ctl, ctl]
    simp only [Tagged.Policy.collectionOperations, proc, Value.asSet_set]
    exact abstract_control_init _ _
  · simpa only [witness_buf] using buf
  · simpa only [witness_interface] using interface

private theorem queue_head_field (graph : Unspecified) {s : S} {head : V} {tail : List V}
    (queue : s (cacheCoordinate 4) = .tuple (head :: tail)) (field : String) :
    queueField graph s field = (head.apply graph (.integer 2)).apply graph (.string field) := by
  have first : (Value.tuple (head :: tail)).apply graph (.integer 1) = head :=
    Value.apply_function _ (Graph.lookup_eq_some.mp (Graph.lookup_tuple _ (i := 0) (by simp)))
  simp only [queueField, queueEntry, queue, first]

private theorem queue_entries_eq {s : S} {as bs : List V}
    (a : s (cacheCoordinate 4) = .tuple as) (b : s (cacheCoordinate 4) = .tuple bs) : as = bs :=
  Value.tuple_injective (a.symm.trans b)

open Classical in
private theorem refinement_next (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature) (ρ : RigidEnv V)
    {s t : S} {processes addresses values : SetData.{0}} {entries more : List V} {limit : Int}
    (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses)
    (val : ρ (interfaceConstant 5) = .set values)
    (capacity : ρ WriteThroughCache.qLen = .integer limit)
    (sendBoolean : BooleanInterface policy (send external))
    (replyBoolean : BooleanInterface policy (reply external))
    (inv : CacheInvariant policy ρ processes addresses values s)
    (queue : s (cacheCoordinate 4) = .tuple entries)
    (nextQueue : t (cacheCoordinate 4) = .tuple more)
    (step : cacheBranchDisjunction (cacheInterpretation policy invalid seq external) ρ s t) :
    let a := readMemory (refinementWitness policy.numeric processes s entries)
    let b := readMemory (refinementWitness policy.numeric processes t more)
    memoryINext memoryCoordinate policy external ρ processes addresses values a b ∨
      observeMemory memoryCoordinate b = observeMemory memoryCoordinate a := by
  rcases step with ⟨p, hp, req | rsp | miss | hit | write | ⟨a, _, evict⟩⟩ | commit | fill
  · replace hp : processes.mem p := by simpa only [proc, Value.mem_set] using hp
    obtain ⟨⟨rdy, ⟨r, hr, sent, hBuf, hCtl⟩, hMem⟩, frame⟩ :=
      (cache_req_endpoints policy invalid seq external ρ s t p addresses values adr val sendBoolean).mp req
    have hQueue := Value.tuple_injective frame
    simp only [List.cons.injEq, and_true] at hQueue
    have eq := queue_entries_eq nextQueue (hQueue.2.trans queue)
    subst more
    left
    refine ⟨p, hp, Or.inl ?_⟩
    simp only [reqStep, witness_ctl, witness_buf, witness_interface, witness_mem]
    refine ⟨?_, ⟨r, hr, sent, hBuf, ?_⟩, by rw [hMem]⟩
    · rw [abstract_control_at policy.numeric _ hp, rdy]
      simp [collapse, Value.string_injective.eq_iff]
    · rw [hCtl, abstract_control_update policy.numeric _ inv.control hp]
      simp [collapse, Value.string_injective.eq_iff]
  · replace hp : processes.mem p := by simpa only [proc, Value.mem_set] using hp
    obtain ⟨⟨done, replied, hCtl, hMemBuf⟩, frame⟩ :=
      (cache_rsp_endpoints policy invalid seq external ρ s t p replyBoolean).mp rsp
    have hQueue := Value.tuple_injective frame
    simp only [List.cons.injEq, and_true] at hQueue
    have eq := queue_entries_eq nextQueue (hQueue.2.trans queue)
    subst more
    have hFrame := Value.tuple_injective hMemBuf
    simp only [List.cons.injEq, and_true] at hFrame
    left
    refine ⟨p, hp, Or.inr (Or.inr ?_)⟩
    simp only [rspStep, witness_ctl, witness_buf, witness_interface, witness_mem]
    refine ⟨?_, replied, ?_, by rw [hFrame.1, hFrame.2]⟩
    · rw [abstract_control_at policy.numeric _ hp, done]
      simp [collapse, Value.string_injective.eq_iff]
    · rw [hCtl, abstract_control_update policy.numeric _ inv.control hp]
      simp [collapse, Value.string_injective.eq_iff]
  · replace hp : processes.mem p := by simpa only [proc, Value.mem_set] using hp
    rw [cache_enqueue_shapes.1] at miss
    obtain ⟨busy, read, _, _, hQueue, hCtl, hInt, hMem, hBuf, _⟩ :=
      (WriteThroughCache.rdMiss_denotation policy invalid seq external ρ s t
        cacheWitnesses p entries limit queue capacity).mp miss
    change ((s (cacheCoordinate 2)).apply policy.numeric p).apply policy.numeric (.string "op") =
      .string "Rd" at read
    change t memInt = s memInt at hInt
    change t (cacheCoordinate 1) = (s (cacheCoordinate 1)).update policy.numeric p _ at hCtl
    change t (cacheCoordinate 4) = (s (cacheCoordinate 4)).append seq
      (.tuple [p, (s (cacheCoordinate 2)).apply policy.numeric p]) at hQueue
    rw [queue, Value.append_tuple] at hQueue
    have eq := queue_entries_eq nextQueue hQueue
    subst more
    right
    change t (cacheCoordinate 2) = s (cacheCoordinate 2) at hBuf
    simp only [observeMemory, witness_interface, witness_mem, witness_ctl, witness_buf]
    change t (cacheCoordinate 0) = s (cacheCoordinate 0) at hMem
    rw [hInt, hMem, hBuf, hCtl, abstract_control_wait policy.numeric inv.control hp busy,
      NamedFunctions.vmem_snoc, vmem_pair_step, ite_eq_left read]
  · replace hp : processes.mem p := by simpa only [proc, Value.mem_set] using hp
    obtain ⟨active, read, present, hBuf, hCtl, frame⟩ :=
      (cache_dord_endpoints policy invalid seq external ρ s t p).mp hit
    have hFrame := Value.tuple_injective frame
    simp only [readHitFrame, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hFrame
    obtain ⟨hInt, hMem, _, hQueue⟩ := hFrame
    have eq := queue_entries_eq nextQueue (hQueue.trans queue)
    subst more
    obtain ⟨old, oldQueue, _, agrees⟩ := inv.queue
    have eq := queue_entries_eq oldQueue.symm queue
    subst old
    have ha := request_address_typed policy.numeric (inv.pending p hp active)
    have value := agrees p _ hp ha present
    have readNotWrite : ((s (cacheCoordinate 2)).apply policy.numeric p).apply policy.numeric (.string "op") ≠ .string "Wr" := by
      rw [read]
      simp [Value.string_injective.eq_iff]
    left
    refine ⟨p, hp, Or.inr (Or.inl ?_)⟩
    simp only [doStep, witness_ctl, witness_mem, witness_buf, witness_interface]
    refine ⟨?_, ?_, ?_, ?_, hInt⟩
    · rw [abstract_control_at policy.numeric _ hp]
      rcases active with busy | waiting
      · simp [busy, collapse, Value.string_injective.eq_iff]
      · simp [waiting, collapse]
    · rw [ite_eq_right readNotWrite, hMem]
    · rw [ite_eq_right readNotWrite, hBuf, value]
    · rw [hCtl, abstract_control_update policy.numeric _ inv.control hp]
      simp [collapse, Value.string_injective.eq_iff]
  · replace hp : processes.mem p := by simpa only [proc, Value.mem_set] using hp
    rw [cache_enqueue_shapes.2] at write
    obtain ⟨busy, write, _, _, hQueue, hBuf, hCtl, hInt, hMem⟩ :=
      (WriteThroughCache.doWr_denotation policy invalid seq external ρ s t
        cacheWitnesses p entries limit queue capacity).mp write
    change t memInt = s memInt at hInt
    change t (cacheCoordinate 1) = (s (cacheCoordinate 1)).update policy.numeric p _ at hCtl
    change t (cacheCoordinate 4) = (s (cacheCoordinate 4)).append seq
      (.tuple [p, (s (cacheCoordinate 2)).apply policy.numeric p]) at hQueue
    rw [queue, Value.append_tuple] at hQueue
    have eq := queue_entries_eq nextQueue hQueue
    subst more
    change (s (cacheCoordinate 1)).apply policy.numeric p = .string "busy" at busy
    change ((s (cacheCoordinate 2)).apply policy.numeric p).apply policy.numeric (.string "op") =
      .string "Wr" at write
    have notRead : ((s (cacheCoordinate 2)).apply policy.numeric p).apply policy.numeric (.string "op") ≠
        .string "Rd" := by
      rw [write]
      simp [Value.string_injective.eq_iff]
    left
    refine ⟨p, hp, Or.inr (Or.inl ?_)⟩
    simp only [doStep, witness_ctl, witness_mem, witness_buf, witness_interface]
    refine ⟨?_, ?_, ?_, ?_, hInt⟩
    · rw [abstract_control_at policy.numeric _ hp, busy]
      simp [collapse, Value.string_injective.eq_iff]
    · change t (cacheCoordinate 0) = s (cacheCoordinate 0) at hMem
      rw [ite_eq_left write, hMem, NamedFunctions.vmem_snoc, vmem_pair_step, ite_eq_right notRead]
    · rw [ite_eq_left write]
      exact hBuf
    · rw [hCtl, abstract_control_update policy.numeric _ inv.control hp]
      simp [collapse, Value.string_injective.eq_iff]
  · obtain ⟨_, _, frame⟩ := (cache_evict_endpoints policy invalid seq external ρ s t p a).mp evict
    have hFrame := Value.tuple_injective frame
    simp only [evictFrame, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hFrame
    obtain ⟨hInt, hMem, hBuf, hCtl, hQueue⟩ := hFrame
    have eq := queue_entries_eq nextQueue (hQueue.trans queue)
    subst more
    right
    simp only [observeMemory, witness_interface, witness_mem, witness_ctl, witness_buf, hInt, hMem, hBuf, hCtl]
  · obtain ⟨⟨nonempty, write⟩, hMem, hQueue, frame⟩ :=
      (cache_memqwr_endpoints policy invalid seq external ρ s t).mp commit
    cases entries with
    | nil => exact (nonempty queue).elim
    | cons head tail =>
        have tailDenotation := cache_tail_shapes.2 ▸
          cache_tail_agrees policy invalid seq external ρ s t 1 head tail queue
        have eq := queue_entries_eq nextQueue (hQueue.trans tailDenotation)
        subst more
        have hFrame := Value.tuple_injective frame
        simp only [writeFrameIds, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hFrame
        obtain ⟨hInt, hBuf, hCtl, _⟩ := hFrame
        have notRead : (head.apply policy.numeric (.integer 2)).apply policy.numeric (.string "op") ≠ .string "Rd" := by
          rw [queue_head_field policy.numeric queue "op"] at write
          rw [write]
          simp [Value.string_injective.eq_iff]
        right
        simp only [observeMemory, witness_interface, witness_mem, witness_ctl, witness_buf, hInt, hBuf, hCtl]
        rw [NamedFunctions.vmem_cons, NamedFunctions.vmemStep, ite_eq_right notRead, hMem,
          queue_head_field policy.numeric queue "adr", queue_head_field policy.numeric queue "val"]
        rfl
  · obtain ⟨⟨nonempty, read⟩, hQueue, _, frame⟩ :=
      (cache_memqrd_endpoints policy invalid seq external ρ s t entries queue).mp fill
    cases entries with
    | nil => exact (nonempty queue).elim
    | cons head tail =>
        have tailDenotation := cache_tail_shapes.1 ▸
          cache_tail_agrees policy invalid seq external ρ s t 0 head tail queue
        have eq := queue_entries_eq nextQueue (hQueue.trans tailDenotation)
        subst more
        have hFrame := Value.tuple_injective frame
        simp only [readFrameIds, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hFrame
        obtain ⟨hInt, hMem, hBuf, hCtl⟩ := hFrame
        rw [queue_head_field policy.numeric queue "op"] at read
        right
        simp only [observeMemory, witness_interface, witness_mem, witness_ctl, witness_buf, hInt, hMem, hBuf, hCtl]
        rw [NamedFunctions.vmem_cons, NamedFunctions.vmemStep, ite_eq_left read]
        rfl

private theorem refinement_stutter (graph : Unspecified) (processes : SetData.{0})
    {s t : S} {entries more : List V}
    (queue : s (cacheCoordinate 4) = .tuple entries)
    (nextQueue : t (cacheCoordinate 4) = .tuple more)
    (stutter : cacheObservationIds.map t = cacheObservationIds.map s) :
    observeMemory memoryCoordinate (readMemory (refinementWitness graph processes t more)) =
      observeMemory memoryCoordinate (readMemory (refinementWitness graph processes s entries)) := by
  simp only [cacheObservationIds, List.map_cons, List.map_nil, List.cons.injEq, and_true] at stutter
  obtain ⟨hInt, hMem, hBuf, hCtl, _, hQueue⟩ := stutter
  have eq := queue_entries_eq nextQueue (hQueue.trans queue)
  subst more
  simp only [observeMemory, witness_interface, witness_mem, witness_ctl, witness_buf, hInt, hMem, hBuf, hCtl]

/-- A synchronized witness for the checked Memory behavior, over the full input
behavior. The invariant is derived from the original concrete Spec. -/
private theorem refinement_behavior (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature)
    (ρ : RigidEnv V) (σ : Behavior S) (processes addresses values : SetData.{0}) (limit : Int)
    (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses)
    (val : ρ (interfaceConstant 5) = .set values)
    (capacity : ρ WriteThroughCache.qLen = .integer limit)
    (sendBoolean : BooleanInterface policy (send external))
    (replyBoolean : BooleanInterface policy (reply external))
    (disjunction : DisjunctionPolicy policy)
    (concrete : (cacheSpec.toFormula (cacheInterpretation policy invalid seq external) ρ).Sat σ) :
    ∃ τ : Behavior MemoryState, (τ.map fun s => s.1.1.1) = σ ∧
      memoryBehavior policy invalid external ρ processes addresses values τ := by
  classical
  have inv := write_through_cache_invariant policy invalid seq external ρ σ processes addresses values limit
    proc adr val capacity sendBoolean replyBoolean disjunction concrete
  obtain ⟨init, next⟩ :=
    (write_through_cache_spec_denotation policy invalid seq external ρ σ disjunction).mp concrete
  let entries (n : Nat) := (inv n).queue.choose
  have queue (n : Nat) : σ n (cacheCoordinate 4) = .tuple (entries n) :=
    (inv n).queue.choose_spec.1.symm
  let witness : Behavior MemoryState := fun n => refinementWitness policy.numeric processes (σ n) (entries n)
  refine ⟨witness, rfl, refinement_initial policy invalid ρ processes proc init (queue 0), ?_⟩
  intro n
  rcases next n with step | stutter
  · exact refinement_next policy invalid seq external ρ proc adr val capacity sendBoolean replyBoolean (inv n)
      (queue n) (queue (n + 1)) step
  · exact Or.inr (refinement_stutter policy.numeric processes (queue n) (queue (n + 1)) stutter)

/-- The second anonymous theorem of the six pinned modules, with the original
QLen assumption represented by its checked positive-natural characterization. -/
private theorem write_through_cache_refinement (policy : Tagged.Policy) (invalid : Tagged.CollectionPolicy)
    (seq : SequencePolicy) (external : ExternalInterpretation V signature)
    (ρ : RigidEnv V) (σ : Behavior S) (processes addresses values : SetData.{0}) (limit : Nat)
    (proc : ρ (interfaceConstant 3) = .set processes)
    (adr : ρ (interfaceConstant 4) = .set addresses)
    (val : ρ (interfaceConstant 5) = .set values)
    (capacity : ρ WriteThroughCache.qLen = .integer limit)
    (_capacityPositive : 0 < limit)
    (sendBoolean : BooleanInterface policy (send external))
    (replyBoolean : BooleanInterface policy (reply external))
    (disjunction : DisjunctionPolicy policy) :
    (refinementStatement.toFormula (cacheInterpretation policy invalid seq external) ρ).Sat σ := by
  rw [refinement_statement_denotation]
  change Formula.Holds σ (Formula.imp _ _) 0
  rw [Formula.holds_imp]
  intro spec
  obtain ⟨τ, hτ, behavior⟩ := refinement_behavior policy invalid seq external ρ σ processes addresses values limit
    proc adr val capacity sendBoolean replyBoolean disjunction spec
  exact (memory_spec_trace_denotation policy invalid external ρ σ processes addresses values proc adr val
    sendBoolean replyBoolean).mpr ⟨τ, hτ ▸ StutterEquiv.refl _, behavior⟩

run_cmd do
  let declarations := [``lowerStatementWithPredecessor, ``refinement_statement_denotation,
    ``refinement_initial, ``refinement_next, ``refinement_stutter, ``refinement_behavior,
    ``write_through_cache_refinement]
  for name in declarations do
    let axioms ← collectAxioms name
    unless axioms.all (· ∈ [``propext, ``Classical.choice, ``Quot.sound]) do
      throwError "unexpected axioms for {name}: {axioms}"
  logInfo m!"Axiom audit passed for {declarations.length} WriteThroughCache refinement declarations"
