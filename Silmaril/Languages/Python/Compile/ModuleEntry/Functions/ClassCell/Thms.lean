module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClassCell.Defs
import Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.ClassCell

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClassCell

open Core.Closure

theorem install_missing (globals : Executor.GlobalLookup) (heap : Heap) (source : Build) :
    install .missing globals heap source = .error (.defined .missingBuildClass) heap := rfl

theorem install_fills (builder : Class.Builder) (globals : Executor.GlobalLookup) (heap reached : Heap)
    (plan : Build) (cls : Value) (success : install builder globals heap plan = .ok cls reached) :
    reached.lookup ⟨heap.next⟩ = some (some cls) :=
  Proofs.Languages.Python.Compile.ModuleEntry.Functions.ClassCell.install_fills builder globals heap reached plan cls success

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClassCell
