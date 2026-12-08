module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.Run.Defs
public import Silmaril.Languages.Python.Symbolic.RangeInit.Composition.Thms

/-! Source AST family for `def gen(): for i in range(STOP): yield i`.
The actual checker computes scope and the actual entry compiler lowers it.
No scope tree or machine program is supplied as source. -/
@[expose] public section
namespace Silmaril.Languages.Python.Symbolic.CheckedRange
open Core.Closure Core.Closure.Executor

/-- Same Source AST form emitted by tools/python-source/source_ast.py. -/
def source (stop : Nat) : Source.Module :=
  { body := [.functionDef "gen" []
    [.for_ (.name "i") (.callWith (.name "range") [(.positional, .integer (Int.ofNat stop))])
      [.expression (.yield_ (some (.name "i")))] []] [] none] }

def expected (stop : Nat) : Generator.Definition :=
  ⟨"gen", 1, [], [.eachRange 0 [.literal (.int (Int.ofNat stop))] [.yieldValue (.local 0)]]⟩

/-- Observation of actual compile success and its complete entry instruction
list, not a fallback path manufacturing code when compilation fails. -/
def lowered (stop : Nat) : Option Generator.Definition :=
  match Compile.ModuleEntry.Functions.Run.compile (source stop) with
  | .ok compiled => match compiled.instructions with
    | [.publishGenerator "gen" definition] => some definition
    | _ => none
  | .error _ => none

def bound (stop : Nat) : Except Generator.Fault Generator.Frame := (expected stop).bind []

def globals : GlobalLookup := fun _ => some (.stockBuiltin .range)
def range (stop : Nat) : RangeArguments := ⟨0, Int.ofNat stop, 1⟩
def initial (stop : Nat) : Generator.Frame := ⟨[none], (expected stop).code, none, none⟩
def initialized (stop : Nat) : Generator.Frame :=
  Machine.RangeInit.resume (initial stop) 0 1 [.yieldValue (.local 0)] []
def allocated (stop : Nat) : Heap := Machine.RangeInit.allocated Heap.empty (range stop)

def entryHeap (stop : Nat) : Heap :=
  (Heap.empty.allocate (.liveIteratorData (.functionGenerator (initial stop)))).2

def rangeHeap (stop : Nat) : Heap := Machine.RangeInit.allocated (entryHeap stop) (range stop)
def waiting (stop : Nat) : Generator.Frame :=
  Machine.RangeInit.resume (initial stop) 0 2 [.yieldValue (.local 0)] []
def yieldedFrame (_stop : Nat) : Generator.Frame :=
  ⟨[some (.int 0)], [], some ⟨0, 2, [.yieldValue (.local 0)], some []⟩, none⟩
def pulledHeap (stop : Nat) : Heap :=
  { rangeHeap stop with contents := fun address => if address = 2 then some (.rangeState .iterator ⟨1, Int.ofNat stop, 1⟩) else (rangeHeap stop).contents address }
def yieldedHeap (stop : Nat) : Heap :=
  { pulledHeap stop with contents := fun address => if address = 0 then some (.liveIteratorData (.functionGenerator (yieldedFrame stop))) else (pulledHeap stop).contents address }
def closedHeap (heap : Heap) : Heap :=
  { heap with contents := fun address => if address = 0 then some (.liveIteratorData .closedGenerator) else heap.contents address }

end Silmaril.Languages.Python.Symbolic.CheckedRange
