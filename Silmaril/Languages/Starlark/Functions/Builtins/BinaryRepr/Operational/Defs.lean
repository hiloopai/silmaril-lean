module

public import Silmaril.Languages.Starlark.Functions.Builtins.BinaryRepr.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.StringQuote.Operational.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.BinaryRepr

open Lists

/-- Quote the original bytes, then account for the extra literal prefix in
both the success and refusal observations. -/
inductive Renders (payload : Array UInt8) : Except Error Lists.Value → Prop where
  | rendered {quoted : List UInt8} : QuotedStringBytes ⟨payload⟩ quoted →
      (98 :: quoted).length ≤ sequenceSizeLimit →
      Renders payload (.ok (Lists.Value.ofStringBytes (98 :: quoted).toArray))
  | oversized {quoted : List UInt8} : QuotedStringBytes ⟨payload⟩ quoted →
      sequenceSizeLimit < (98 :: quoted).length →
      Renders payload (.error (.sequenceSizeLimit (98 :: quoted).length))

end Silmaril.Languages.Starlark.Functions.Builtins.BinaryRepr
