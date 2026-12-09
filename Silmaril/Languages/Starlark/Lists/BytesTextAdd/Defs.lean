module

public import Silmaril.Languages.Starlark.Lists.Core.Defs

public section

namespace Silmaril.Languages.Starlark.Lists.BytesTextAdd

/-- The only operand types eligible for the mixed addition fault. Raw text
is still a string, not a bytes value, even when its payload is malformed. -/
inductive Operands : List Value → BytesTextOrder → Prop where
  | bytesString (bytes : Array UInt8) (text : String) : Operands [.bytes bytes, .string text] .bytesLeft
  | bytesRawString (bytes : Array UInt8) (text : RawString) : Operands [.bytes bytes, .rawString text] .bytesLeft
  | stringBytes (text : String) (bytes : Array UInt8) : Operands [.string text, .bytes bytes] .bytesRight
  | rawStringBytes (text : RawString) (bytes : Array UInt8) : Operands [.rawString text, .bytes bytes] .bytesRight

end Silmaril.Languages.Starlark.Lists.BytesTextAdd
