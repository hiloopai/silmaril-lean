module

public import Silmaril.Logic.Milawa.Admission.Extension.Defs

public section

namespace Silmaril.Milawa.Admission

/-- An in-process result whose model transfer follows the checks of this range.
The starting history is an index, and the transfer proof is erased. -/
structure CheckedRange (start : State) where
  finish : State
  preserves : start.HasModel → finish.HasModel

def CheckedRange.empty (start : State) : CheckedRange start := ⟨start, id⟩

def CheckedRange.append {start : State} (earlier : CheckedRange start)
    (suffix : CheckedRange earlier.finish) : CheckedRange start :=
  ⟨suffix.finish, fun model => suffix.preserves (earlier.preserves model)⟩

end Silmaril.Milawa.Admission
