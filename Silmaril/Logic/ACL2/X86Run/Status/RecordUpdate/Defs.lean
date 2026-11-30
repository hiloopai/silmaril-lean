module

public import Silmaril.Logic.ACL2.X86Run.Status.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status

open Standard

/-- The total X86REC-SET1 recursion. The caller supplies the repaired entry
spine and the fixed value when using this inside a persistent record update. -/
def setEntries (p : RecordPrimitives) (key fallback value : Object) : Object → Object
  | .cons entry tail =>
    if p.keyBefore key entry.car then
      if value = fallback then .cons entry tail else .cons (.cons key value) (.cons entry tail)
    else if key = entry.car then
      if value = fallback then tail else .cons (.cons key value) tail
    else .cons entry (setEntries p key fallback value tail)
  | atom =>
    if value = fallback then atom else .cons (.cons key value) atom

end Silmaril.Logic.ACL2.X86Run.Status
