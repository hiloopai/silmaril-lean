module

public import Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LiteralDoc.Defs
import Silmaril.Languages.Python.Core.Closure.Thms

@[expose] public section
namespace Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LiteralDoc

open Core.Closure (Function Heap)

theorem capture_code (heap : Heap) (fn : Function) (doc : Core.Text) :
    (capture heap fn doc).1.code = fn.code := rfl

theorem capture_entry (heap : Heap) (fn : Function) (doc : Core.Text) :
    (capture heap fn doc).2.lookup ⟨heap.next⟩ = some (some (.dictionaryData [(key, .text doc)])) :=
  Heap.lookup_allocate_new heap (.dictionaryData [(key, .text doc)])

end Silmaril.Languages.Python.Compile.ModuleEntry.Functions.LiteralDoc
