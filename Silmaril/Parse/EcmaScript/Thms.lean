module

public import Silmaril.Parse.EcmaScript.Defs

/-! # Public facts for the bounded ECMAScript profile -/

@[expose] public section

namespace Silmaril.Parse.EcmaScript

theorem parseModule?_rejects_invalid_utf8 :
    (parseModule? [0xC0, 0x80]).isNone := by decide

end Silmaril.Parse.EcmaScript
