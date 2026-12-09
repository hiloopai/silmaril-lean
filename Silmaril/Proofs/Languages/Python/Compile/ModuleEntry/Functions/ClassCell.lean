module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClassCell.Defs

public section
namespace Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.ClassCell

open Silmaril.Languages.Python.Core.Closure
open Silmaril.Languages.Python.Compile.ModuleEntry.Functions.ClassCell

theorem install_fills (builder : Class.Builder) (globals : Executor.GlobalLookup) (heap reached : Heap)
    (plan : Build) (cls : Value) (success : install builder globals heap plan = .ok cls reached) :
    reached.lookup ⟨heap.next⟩ = some (some cls) := by
  simp only [install, Frame.fresh] at success
  split at success
  · contradiction
  · rename_i value built run
    by_cases valid : heap.next < built.next
    · simp [Heap.write, valid] at success
      obtain ⟨rfl, rfl⟩ := success
      simp [Heap.lookup, valid]
    · simp [Heap.write, valid] at success

end Silmaril.Proofs.Languages.Python.Compile.ModuleEntry.Functions.ClassCell
