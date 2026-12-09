module

public import Silmaril.Languages.Python.Symbolic.LivePull.Defs
public import Silmaril.Languages.Python.Core.Closure.Executor.Defs

@[expose] public section
namespace Silmaril.Languages.Python.Symbolic.LivePull.Runtime
open Core.Closure

def Performed (heap : Heap) (address : Nat) (value : Int) (reached : Heap) : Prop :=
  ∃ cursor next, Iterator.rangeCursor? heap .iterator ⟨address⟩ = some cursor ∧
    cursor.advance = some (value, next) ∧
    heap.write ⟨address⟩ (.rangeState .iterator next) = some reached

end Silmaril.Languages.Python.Symbolic.LivePull.Runtime
