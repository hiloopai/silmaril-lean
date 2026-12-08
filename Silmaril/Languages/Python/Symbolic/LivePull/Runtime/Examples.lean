module

public import Silmaril.Languages.Python.Symbolic.LivePull.Runtime.Thms

@[expose] public section
namespace Silmaril.Languages.Python.Symbolic.LivePull.Runtime.Examples
open Core.Closure Core.Closure.Executor Machine.LivePull Semantics.SOS

def cursor : Iterator.RangeCursor := ⟨4, 6, 1⟩
def next : Iterator.RangeCursor := ⟨5, 6, 1⟩
def heap : Heap := ⟨2, fun address => if address = 0 then some (.rangeState .iterator cursor)
  else some (.int 99), [("kept", .int 11)], []⟩
def reached : Heap :=
  { heap with contents := fun address => if address = 0 then some (.rangeState .iterator next) else heap.contents address }
def active : Generator.Loop := ⟨0, 0, [.yieldValue (.local 0)], none⟩
def frame : Generator.Frame := ⟨[none], [.step (.yieldValue (.literal (.int 99)))], some active, none⟩
def residual : Generator.Frame :=
  { frame with locals := [some (.int 4)], loop := some { active with pending := some active.body } }

theorem step : Machine.LivePull.Step ⟨heap, frame⟩ (.value (.int 4)) ⟨reached, residual⟩ :=
  .pull rfl rfl rfl rfl rfl rfl

theorem derives : Derives rules (.step ⟨heap, frame⟩ (.value (.int 4)) ⟨reached, residual⟩) :=
  (step_iff_derivation ..).mp step

theorem actual_performer (globals : GlobalLookup) (table : CodeTable) :
    performGenerator Preparation.ordinary globals table heap (.pull 0) = .ok (.value (.int 4)) reached := rfl

theorem cursor_advanced : Iterator.rangeCursor? reached .iterator ⟨0⟩ = some next := rfl
theorem other_cell_kept : reached.contents 1 = heap.contents 1 := rfl
theorem globals_kept : reached.globalWrites = heap.globalWrites := rfl

theorem actual_yield (globals : GlobalLookup) (table : CodeTable) :
    Generator.run (performGenerator Preparation.ordinary globals table) 2 frame heap =
      (.yielded (.int 4) { residual with loop := some { active with pending := some [] } }, reached) := rfl

def badFrame : Generator.Frame := { frame with locals := [] }

theorem frame_refusal_after_advance (globals : GlobalLookup) (table : CodeTable) :
    Generator.run (performGenerator Preparation.ordinary globals table) 2 badFrame heap =
      (.refused .badSlot, reached) := rfl

theorem no_bad_derivation (residual : Generator.Frame) : ¬ Derives rules
    (.step ⟨heap, badFrame⟩ (.value (.int 4)) ⟨reached, residual⟩) :=
  fun derived => undefined_not_step rfl rfl ((step_iff_derivation ..).mpr derived)

theorem invalid_performer_failure (globals : GlobalLookup) (table : CodeTable) :
    Generator.run (performGenerator Preparation.ordinary globals table) 2 frame Heap.empty =
      (.failed .unsupportedPreparedCall, Heap.empty) := rfl

#print axioms derives
#print axioms actual_yield
#print axioms frame_refusal_after_advance
#print axioms no_bad_derivation
end Silmaril.Languages.Python.Symbolic.LivePull.Runtime.Examples
