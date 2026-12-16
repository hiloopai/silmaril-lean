module

public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks.Defs
public import Silmaril.Calculi.MLIRSSA.Ordered.Loops.Captures.Recursive.Indexed.Thms

public section

namespace Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks.Proofs

open Traces (observes start first_iff_poll target treeObserves)

private theorem call {q : Traces.Config model (row Byte)} {a : Traces.Request model}
    {k : Traces.Reply model a → Traces.Config model (row Byte)} {es last}
    (h : Traces.poll 16 q = .inl (.ask a k))
    (more : observes (k (Traces.respond (pureOps Walk.arith) a)) (.after es last)) :
    observes q (.after (⟨a, Traces.respond (pureOps Walk.arith) a⟩ :: es) last) := by
  obtain ⟨u, path, stop⟩ := more
  exact ⟨u, .stepL (Traces.step_of_poll h rfl) path, stop⟩

theorem execution (alt : Bool) :
    observes (start model (close (walk alt)) (input model exampleInput) ()) (observed alt) := by
  cases alt
  · iterate 16 refine call rfl ?_
    exact ⟨_, .refl, (first_iff_poll _ _).2 ⟨16, rfl⟩⟩
  · iterate 12 refine call rfl ?_
    exact ⟨_, .refl, (first_iff_poll _ _).2 ⟨16, rfl⟩⟩

theorem trace_iff (alt : Bool) (o : Traces.Observation model (row Byte)) :
    treeObserves (target model (lower (walk alt)) (input model exampleInput) ()) o ↔ o = observed alt :=
  Traces.deterministic_iff (execution alt) o

theorem outcome (alt : Bool) :
    (interpretation model).interp (lower (walk alt)) (.unit, (input model exampleInput, ())) =
      {answer Walk.arith (byte 13)} := by
  erw [← Traces.target_outputs]
  refine Set.ext fun r => ?_
  erw [Traces.mem_outputs, Set.mem_singleton_iff]
  constructor
  · rintro ⟨es, h⟩
    exact Traces.Ending.returned.inj (Traces.Observation.after.inj ((trace_iff alt _).1 h)).2
  · rintro rfl
    exact ⟨_, (trace_iff alt _).2 rfl⟩

theorem rejected : ¬ (Indexed.equation program wrong).Holds (Indexed.model model) := by
  intro h
  have eq := (Indexed.satisfaction _ _ _).1 h (input model exampleInput) () (observed false)
  have same := (trace_iff true _).1 (eq.mp ((trace_iff false _).2 rfl))
  have count := congrArg List.length (Traces.Observation.after.inj same).1
  cases count

end Silmaril.MLIRSSA.Ordered.Loops.Captures.Recursive.Chunks.Proofs
