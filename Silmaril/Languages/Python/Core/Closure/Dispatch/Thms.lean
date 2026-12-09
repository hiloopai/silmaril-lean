module

public import Silmaril.Languages.Python.Core.Closure.Dispatch.Defs
import Silmaril.Proofs.Languages.Python.Core.Closure.Dispatch.Correspondence

public section

namespace Silmaril.Languages.Python.Core.Closure.Dispatch

variable {Body Continuation : Layout → Type} {table : CodeTable Body}

theorem resolve_iff {ref : CodeRef} {definition : Definition Body ref.layout} :
    resolve table ref = .ok definition ↔ Resolves table ref definition :=
  Proofs.Languages.Python.Core.Closure.Dispatch.resolve_iff

theorem resolve_missing {ref : CodeRef} (missing : table ref.key = none) :
    resolve table ref = .error (.missingCode ref.key) := by
  simp [resolve, missing]

theorem resolve_layout_mismatch {ref : CodeRef} {entry : Entry Body}
    (found : table ref.key = some entry) (different : entry.layout ≠ ref.layout) :
    resolve table ref = .error (.layoutMismatch ref.layout entry.layout) := by
  simp [resolve, found, different]

/-- The saved-suffix binder receives the original values and the reached
heap. An arity error happens before any callee frame is reserved. -/
theorem bindDefinition_saved {fn : Function} {definition : Definition Body fn.code.layout}
    {arguments : List Value} {heap : Heap} {saved : Call.PositionalDefaults definition.parameters}
    (live : Call.firstDangling fn heap = none) (fixed : definition.collectPositionals = false)
    (defaults : definition.savedPositionals = some saved) (noMapping : definition.keywordCollector = none) :
    bindDefinition fn definition arguments heap = saved.bind arguments (fn.freshFrame heap) := by
  cases completed : saved.complete arguments <;>
    simp [bindDefinition, prepareInputs, live, fixed, defaults, noMapping, Call.PositionalDefaults.bind,
      completed, Except.map, Except.bind]

theorem dispatch_iff {callee : Value} {arguments : List Value} {heap : Heap}
    {caller : Call.Saved Continuation} {stack : List (Call.Saved Continuation)}
    {active : Active Body Continuation} :
    dispatch table callee arguments heap caller stack = .ok active ↔
      Dispatches table arguments heap caller stack callee active :=
  ⟨Proofs.Languages.Python.Core.Closure.Dispatch.dispatch_sound,
    Proofs.Languages.Python.Core.Closure.Dispatch.dispatch_complete⟩

end Silmaril.Languages.Python.Core.Closure.Dispatch
