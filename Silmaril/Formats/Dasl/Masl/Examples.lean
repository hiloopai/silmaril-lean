module

import Silmaril.Formats.Dasl.Masl.Thms

namespace Silmaril.Formats.Dasl.Masl

example : classify (.scalar (.data .null) : Value) = none := by rfl

example (cid : Cid) :
    validate (.map (.objCons "src" (.scalar (.link cid)) (.objNil)) : Value) = true := by
  simp [validate, validateEntries, objectEntries, member, link?, wellFormed?]

example :
    validate (.map (.objCons "version"
      (.scalar (.data (.number (.integer (.uint 1)))))
      (.objCons "roots" (.list .nil) .objNil)) : Value) = true := by
  simp [validate, validateEntries, objectEntries, member, allLinks, isOne, wellFormed?]

end Silmaril.Formats.Dasl.Masl
