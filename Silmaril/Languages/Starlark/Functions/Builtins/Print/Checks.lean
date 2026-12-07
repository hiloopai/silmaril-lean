module

import Silmaril.Languages.Starlark.Functions.Builtins.Print.Thms
meta import Silmaril.Languages.Starlark.Functions.Builtins.Print.Defs

namespace Silmaril.Languages.Starlark.Functions.Builtins.Print

open Lists

private def payloadIs (bytes : Array UInt8) : Except Fault (Array UInt8) → Bool
  | .ok payload => bytes == payload
  | .error _ => false

-- Raw octets at the top level and in a raw separator, without newline framing.
example : payloadIs #[97, 128, 0, 255, 128, 98] (prepare #[]
    ⟨[.string "a", .bytes #[0, 255], .string "b"], [("sep", Lists.Value.ofStringBytes #[128])]⟩) = true := by decide

-- Keyword failures win even when the heap is not usable for rendering.
example : prepare #[] ⟨[.list 99], [("sep", .string ""), ("sep", .scalar .none), ("other", .scalar .none)]⟩ =
    .error .duplicateSeparator := rfl

example : prepare #[] ⟨[.list 99], [("sep", .scalar .none), ("sep", .string "!")]⟩ =
    .error (.separatorType (.scalar .none)) := rfl

example : prepare #[] ⟨[.list 99], [("other", .scalar .none), ("sep", .scalar .none)]⟩ =
    .error (.unexpectedKeyword "other") := rfl

-- The checked renderer quotes aggregate leaves; a separator is not a
-- positional and an empty message would still be one potential callback.
private def aggregate : Bool := payloadIs "[\"x\"] z".toUTF8.data
  (prepare #[⟨.list [.string "x"], false⟩] ⟨[.list 0, .string "z"], []⟩)

#guard aggregate

end Silmaril.Languages.Starlark.Functions.Builtins.Print
