module

public import Silmaril.Languages.Python.Symbolic.Exhaustion.Runtime.Thms

/-! Actual performer and nested outer-continuation controls. -/
@[expose] public section
namespace Silmaril.Languages.Python.Symbolic.Exhaustion.Runtime.Examples
open Core.Closure Core.Closure.Executor Machine.Exhaustion Semantics.SOS

def cursor : Iterator.RangeCursor := ⟨2, 2, 1⟩
def heap : Heap := ⟨1, fun _ => some (.rangeState .iterator cursor), [("kept", .int 11)], []⟩
def active : Generator.Loop := ⟨99, 0, [.yieldValue (.literal (.int 3))], none⟩
/-- Target 99 is intentionally undefined. Exhaustion must not write it. The
outer while suffix still has to retest its guard before yielding the suffix. -/
def frame : Generator.Frame := ⟨[],
  [.whileSuffix (.literal (.int 0)) (.literal (.int 0)) [] [],
   .step (.yieldValue (.literal (.int 9)))], some active, some 17⟩

theorem recognized : Iterator.rangeCursor? heap .iterator ⟨0⟩ = some cursor := rfl
theorem finished : cursor.advance = none := rfl

theorem step : Machine.Exhaustion.Step ⟨heap, frame⟩ .exhausted ⟨heap, resume frame⟩ :=
  .exhausted rfl rfl recognized finished

theorem derives : Derives rules (.step ⟨heap, frame⟩ .exhausted ⟨heap, resume frame⟩) :=
  (step_iff_derivation ..).mp step

theorem undefined_write : frame.write active.target (.int 7) = .error .badSlot := rfl

theorem actual_performer (globals : GlobalLookup) (table : CodeTable) :
    performGenerator Preparation.ordinary globals table heap (.pull 0) = .ok .exhausted heap :=
  (perform_iff ..).mpr ⟨cursor, recognized, finished⟩

theorem nested_resume (globals : GlobalLookup) (table : CodeTable) :
    Generator.run (performGenerator Preparation.ordinary globals table) 4 frame heap =
      (.yielded (.int 9) ⟨[], [], none, some 17⟩, heap) := rfl

theorem invalid_cursor : Iterator.rangeCursor? Heap.empty .iterator ⟨0⟩ = none := rfl

theorem invalid_performer (globals : GlobalLookup) (table : CodeTable) :
    performGenerator Preparation.ordinary globals table Heap.empty (.pull 0) =
      .error .unsupportedPreparedCall Heap.empty := rfl

theorem invalid_no_derivation : ¬ Derives rules
    (.step ⟨Heap.empty, frame⟩ .exhausted ⟨Heap.empty, resume frame⟩) :=
  fun derived => invalid_not_step rfl invalid_cursor _ _ ((step_iff_derivation ..).mpr derived)

/-- The real runner keeps external failure and the reached heap. -/
theorem external_failure_control (globals : GlobalLookup) (table : CodeTable) :
    Generator.run (performGenerator Preparation.ordinary globals table) 4 frame Heap.empty =
      (.failed .unsupportedPreparedCall, Heap.empty) :=
  external_failure _ rfl rfl (invalid_performer globals table) 3

def liveHeap : Heap := { heap with contents := fun _ => some (.rangeState .iterator ⟨0, 1, 1⟩) }

theorem live_no_derivation : ¬ Derives rules
    (.step ⟨liveHeap, frame⟩ .exhausted ⟨liveHeap, resume frame⟩) :=
  fun derived => live_not_step rfl rfl (by decide) _ _ ((step_iff_derivation ..).mpr derived)

#print axioms derives
#print axioms nested_resume
#print axioms invalid_no_derivation
#print axioms external_failure_control
end Silmaril.Languages.Python.Symbolic.Exhaustion.Runtime.Examples
