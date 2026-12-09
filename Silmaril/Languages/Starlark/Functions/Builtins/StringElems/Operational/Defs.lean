module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringElems.Defs

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- A one-byte string element uses the ordinary text representation precisely
when its byte is a complete UTF-8 encoding. -/
inductive StringElement (byte : UInt8) : Lists.Value → Prop where
  | text (valid : (ByteArray.mk #[byte]).IsValidUTF8) :
      StringElement byte (.string (String.fromUTF8 ⟨#[byte]⟩ valid))
  | raw (invalid : ¬ (ByteArray.mk #[byte]).IsValidUTF8) :
      StringElement byte (.rawString ⟨#[byte], invalid⟩)

/-- Materialization emits one string per byte, in order. -/
inductive StringElements : List UInt8 → List Lists.Value → Prop where
  | empty : StringElements [] []
  | next {byte : UInt8} {bytes : List UInt8} {value : Lists.Value} {values : List Lists.Value} :
      StringElement byte value → StringElements bytes values →
      StringElements (byte :: bytes) (value :: values)

end Silmaril.Languages.Starlark.Functions.Builtins
