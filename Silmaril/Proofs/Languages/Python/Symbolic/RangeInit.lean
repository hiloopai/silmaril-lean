module

public import Silmaril.Languages.Python.Symbolic.RangeInit.Defs

public section
namespace Silmaril.Languages.Python.Symbolic.RangeInit.Proofs
open Core.Closure Core.Closure.Executor Machine.RangeInit Semantics.SOS

theorem sound {globals : GlobalLookup} {judgment : Judgment}
    (derived : Derives (rules globals) judgment) : Meaning globals judgment := by
  induction derived with
  | @apply rule member premises ih =>
    cases member with
    | prepare prepared => exact prepared
    | allocate allocated => exact allocated
    | @acquire heap middle reached frame range rangeId iteratorId target args body rest idle pending =>
      exact .acquire idle pending
        (ih (.prepare heap frame args range) (by simp))
        (ih (.allocate heap (.rangeState .value (cursor range)) rangeId middle) (by simp))
        (ih (.allocate middle (.rangeState .iterator (cursor range)) iteratorId reached) (by simp))

theorem complete {globals : GlobalLookup} {before after : Memory} {reply : Generator.Reply}
    (step : Machine.RangeInit.Step globals before reply after) :
    Derives (rules globals) (.step before reply after) := by
  cases step with
  | @acquire heap middle reached frame range rangeId iteratorId target args body rest idle pending prepared first second =>
    refine Derives.apply (r := (⟨[Judgment.prepare heap frame args range,
      .allocate heap (.rangeState .value (cursor range)) rangeId middle,
      .allocate middle (.rangeState .iterator (cursor range)) iteratorId reached],
      .step ⟨heap, frame⟩ (.cursor iteratorId.address)
        ⟨reached, resume frame target iteratorId.address body rest⟩⟩ : Rule Judgment)) ?_ ?_
    · exact Instance.acquire idle pending
    · intro judgment member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact Derives.apply (r := ⟨[], _⟩) (Instance.prepare prepared) (by simp)
      · exact Derives.apply (r := ⟨[], _⟩) (Instance.allocate first) (by simp)
      · exact Derives.apply (r := ⟨[], _⟩) (Instance.allocate second) (by simp)

theorem step_iff_derivation (globals : GlobalLookup) (before after : Memory) (reply : Generator.Reply) :
    Machine.RangeInit.Step globals before reply after ↔ Derives (rules globals) (.step before reply after) :=
  ⟨complete, sound⟩

theorem perform_iff (globals : GlobalLookup) (table : CodeTable) (heap reached : Heap)
    (frame : Generator.Frame) (args : List Generator.Read) (identity : Nat) :
    performGenerator Preparation.ordinary globals table heap (.acquireRange args frame) =
      .ok (.cursor identity) reached ↔
    ∃ range, prepareGeneratorRange globals heap frame args = .ok range ∧
      identity = address heap range ∧ reached = allocated heap range := by
  unfold performGenerator
  cases prepared : prepareGeneratorRange globals heap frame args with
  | error failure => simp [Preparation.ordinary, prepared]
  | ok range => simp [Preparation.ordinary, prepared, address, valueHeap, allocated, cursor, eq_comm]

theorem machine_iff (globals : GlobalLookup) (table : CodeTable) (heap reached : Heap)
    (frame : Generator.Frame) (target identity : Nat) (args : List Generator.Read)
    (body : List Generator.Step) (rest : List Generator.Clause)
    (idle : frame.loop = none) (pending : frame.pending = .eachRange target args body :: rest) :
    Machine.RangeInit.Step globals ⟨heap, frame⟩ (.cursor identity)
      ⟨reached, resume frame target identity body rest⟩ ↔
    performGenerator Preparation.ordinary globals table heap (.acquireRange args frame) =
      .ok (.cursor identity) reached := by
  rw [perform_iff]
  constructor
  · intro step
    cases step with
    | acquire _ pending' prepared first second =>
      have same := List.cons.inj (pending.symm.trans pending')
      cases same.1
      cases first.symm
      cases second.symm
      exact ⟨_, prepared, rfl, rfl⟩
  · rintro ⟨range, prepared, rfl, rfl⟩
    exact .acquire idle pending prepared rfl rfl

theorem run_initialized (globals : GlobalLookup) (table : CodeTable) (heap : Heap)
    (frame : Generator.Frame) (target : Nat) (args : List Generator.Read)
    (body : List Generator.Step) (rest : List Generator.Clause) (range : RangeArguments)
    (idle : frame.loop = none) (pending : frame.pending = .eachRange target args body :: rest)
    (prepared : prepareGeneratorRange globals heap frame args = .ok range) (fuel : Nat) :
    Generator.run (performGenerator Preparation.ordinary globals table) (fuel + 1) frame heap =
      Generator.run (performGenerator Preparation.ordinary globals table) fuel
        (resume frame target (address heap range) body rest) (allocated heap range) := by
  simp [Generator.run, Generator.decide, idle, pending, performGenerator, prepared,
    Preparation.ordinary, resume, address, valueHeap, allocated, cursor]

theorem preparation_failure (globals : GlobalLookup) (table : CodeTable) (heap : Heap)
    (frame : Generator.Frame) (target : Nat) (args : List Generator.Read)
    (body : List Generator.Step) (rest : List Generator.Clause) (failure : Failure)
    (idle : frame.loop = none) (pending : frame.pending = .eachRange target args body :: rest)
    (failed : prepareGeneratorRange globals heap frame args = .error failure) (fuel : Nat) :
    Generator.run (performGenerator Preparation.ordinary globals table) (fuel + 1) frame heap =
      (.failed failure, heap) := by
  simp [Generator.run, Generator.decide, idle, pending, performGenerator, Preparation.ordinary, failed]

end Silmaril.Languages.Python.Symbolic.RangeInit.Proofs
