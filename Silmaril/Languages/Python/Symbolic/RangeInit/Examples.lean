module

public import Silmaril.Languages.Python.Symbolic.RangeInit.Composition.Thms

@[expose] public section
namespace Silmaril.Languages.Python.Symbolic.RangeInit.Examples
open Core.Closure Core.Closure.Executor Machine.RangeInit Semantics.SOS

def globals : GlobalLookup := fun _ => some (.stockBuiltin .range)
def heap : Heap := ⟨1, fun _ => some (.int 42), [("kept", .int 9)], []⟩
def args : List Generator.Read := [.literal (.int 1)]
def body : List Generator.Step := [.yieldValue (.local 0)]
def rest : List Generator.Clause := [.step (.yieldValue (.literal (.int 99)))]
def frame : Generator.Frame := ⟨[none], [.eachRange 0 args body] ++ rest, none, none⟩
def range : RangeArguments := ⟨0, 1, 1⟩
def initialized : Generator.Frame := resume frame 0 (address heap range) body rest

theorem prepared : prepareGeneratorRange globals heap frame args = .ok range := rfl

theorem step : Machine.RangeInit.Step globals ⟨heap, frame⟩ (.cursor 2)
    ⟨allocated heap range, initialized⟩ := .acquire rfl rfl prepared rfl rfl

theorem derives : Derives (rules globals)
    (.step ⟨heap, frame⟩ (.cursor 2) ⟨allocated heap range, initialized⟩) :=
  (step_iff_derivation ..).mp step

theorem identities_and_frontier : address heap range = 2 ∧ (allocated heap range).next = 3 := ⟨rfl, rfl⟩
theorem prior_cell_kept : (allocated heap range).contents 0 = heap.contents 0 := rfl

def pulledHeap : Heap :=
  { allocated heap range with contents := fun index => if index = 2 then some (.rangeState .iterator ⟨1, 1, 1⟩) else (allocated heap range).contents index }
def pulledFrame : Generator.Frame :=
  { initialized with locals := [some (.int 0)], loop := some ⟨0, 2, body, some body⟩ }

theorem first_live_pull : Machine.LivePull.Step
    ⟨allocated heap range, initialized⟩ (.value (.int 0)) ⟨pulledHeap, pulledFrame⟩ :=
  first_pull heap pulledHeap range frame pulledFrame 0 body rest 0 ⟨1, 1, 1⟩ rfl rfl rfl

theorem first_live_derivation : Derives LivePull.rules
    (.step ⟨allocated heap range, initialized⟩ (.value (.int 0)) ⟨pulledHeap, pulledFrame⟩) :=
  (LivePull.step_iff_derivation ..).mp first_live_pull

theorem actual_allocate_pull_yield (table : CodeTable) :
    Generator.run (performGenerator Preparation.ordinary globals table) 3 frame heap =
      (.yielded (.int 0) { pulledFrame with loop := some ⟨0, 2, body, some []⟩ }, pulledHeap) := rfl

def emptyArgs : List Generator.Read := [.literal (.int 0)]
def emptyFrame : Generator.Frame := { frame with pending := .eachRange 0 emptyArgs body :: rest }
def emptyRange : RangeArguments := ⟨0, 0, 1⟩

theorem first_empty_exhaustion : Machine.Exhaustion.Step
    ⟨allocated heap emptyRange, resume emptyFrame 0 2 body rest⟩ .exhausted
    ⟨allocated heap emptyRange, Machine.Exhaustion.resume (resume emptyFrame 0 2 body rest)⟩ :=
  first_exhaustion heap emptyRange emptyFrame 0 body rest rfl

theorem first_empty_derivation : Derives Exhaustion.rules
    (.step ⟨allocated heap emptyRange, resume emptyFrame 0 2 body rest⟩ .exhausted
      ⟨allocated heap emptyRange, Machine.Exhaustion.resume (resume emptyFrame 0 2 body rest)⟩) :=
  (Exhaustion.step_iff_derivation ..).mp first_empty_exhaustion

theorem actual_allocate_exhaust_yield (table : CodeTable) :
    Generator.run (performGenerator Preparation.ordinary globals table) 3 emptyFrame heap =
      (.yielded (.int 99) ⟨[none], [], none, none⟩, allocated heap emptyRange) := rfl

theorem missing_range_fails_without_allocation (table : CodeTable) :
    Generator.run (performGenerator Preparation.ordinary (fun _ => none) table) 3 frame heap =
      (.failed (.defined (.nameError "range")), heap) := rfl

#print axioms derives
#print axioms first_live_pull
#print axioms actual_allocate_pull_yield
#print axioms first_empty_exhaustion
#print axioms actual_allocate_exhaust_yield
end Silmaril.Languages.Python.Symbolic.RangeInit.Examples
