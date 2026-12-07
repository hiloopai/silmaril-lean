module

public import Silmaril.Formats.Dasl.Masl.Defs

@[expose] public section

namespace Silmaril.Formats.Dasl.Masl

theorem invalid_non_object : validate (.scalar (.data .null) : Value) = false := by
  rfl

theorem valid_single (cid : Cid) :
    validate (.map (.objCons "src" (.scalar (.link cid)) (.objNil)) : Value) = true := by
  simp [validate, validateEntries, objectEntries, member, link?, wellFormed?]

theorem invalid_relative_resource :
    validate (.map (.objCons "resources"
      (.map (.objCons "relative" (.map (.objNil)) (.objNil))) (.objNil)) : Value) = false := by
  simp [validate, validateEntries, objectEntries, member, resourceEntries, path]

end Silmaril.Formats.Dasl.Masl
