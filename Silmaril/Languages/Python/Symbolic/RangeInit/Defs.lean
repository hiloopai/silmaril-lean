module

public import Silmaril.Languages.Python.Machine.RangeInit.Defs
public import Silmaril.Semantics.SOS.Defs

@[expose] public section
namespace Silmaril.Languages.Python.Symbolic.RangeInit
open Core.Closure Core.Closure.Executor Machine.RangeInit Semantics.SOS

inductive Judgment where
  | prepare (heap : Heap) (frame : Generator.Frame) (args : List Generator.Read) (range : RangeArguments)
  | allocate (heap : Heap) (value : Value) (identity : CellId) (reached : Heap)
  | step (before : Memory) (reply : Generator.Reply) (after : Memory)

inductive Instance (globals : GlobalLookup) : Rule Judgment → Prop where
  | prepare {heap frame args range}
      (prepared : prepareGeneratorRange globals heap frame args = .ok range) :
      Instance globals ⟨[], .prepare heap frame args range⟩
  | allocate {heap value identity reached} (allocated : heap.allocate value = (identity, reached)) :
      Instance globals ⟨[], .allocate heap value identity reached⟩
  | acquire {heap middle reached frame range rangeId iteratorId target args body rest}
      (idle : frame.loop = none) (pending : frame.pending = .eachRange target args body :: rest) :
      Instance globals ⟨[.prepare heap frame args range,
        .allocate heap (.rangeState .value (cursor range)) rangeId middle,
        .allocate middle (.rangeState .iterator (cursor range)) iteratorId reached],
        .step ⟨heap, frame⟩ (.cursor iteratorId.address)
          ⟨reached, resume frame target iteratorId.address body rest⟩⟩

def rules (globals : GlobalLookup) : Set (Rule Judgment) := { rule | Instance globals rule }

def Meaning (globals : GlobalLookup) : Judgment → Prop
  | .prepare heap frame args range => prepareGeneratorRange globals heap frame args = .ok range
  | .allocate heap value identity reached => heap.allocate value = (identity, reached)
  | .step before reply after => Machine.RangeInit.Step globals before reply after

end Silmaril.Languages.Python.Symbolic.RangeInit
