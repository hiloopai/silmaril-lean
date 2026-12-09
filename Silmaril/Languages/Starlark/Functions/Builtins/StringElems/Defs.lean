module

public import Silmaril.Languages.Starlark.Lists.Iteration.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

/-- Raw byte observations of a valid Starlark text string. The bytes are
kept independently of UTF-8 decoding so interior fragments are never
replaced or silently decoded. -/
def stringBytes (text : String) : ByteArray := text.toUTF8

def stringByteElements (text : String) : List UInt8 := stringBytes text |>.toList

def stringByteAt (text : String) (index : Nat) : Option UInt8 :=
  (stringByteElements text)[index]?

def stringByteLength (text : String) : Nat :=
  (stringBytes text).size

/-- Materialize one Starlark string for each byte of the immutable view. -/
def stringElemsValues (bytes : Array UInt8) : List Lists.Value :=
  (Lists.Iteration.Cursor.stringElems bytes 0).collect

end Silmaril.Languages.Starlark.Functions.Builtins
