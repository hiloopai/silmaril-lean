module

public import Silmaril.Languages.Starlark.Lists.Core.Defs

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.BinaryConcat

/-- Join original octets after checking the total byte count, without
converting to text or allocating a canonical heap cell. -/
def join (left right : Array UInt8) : Meaning Value := fromExcept do
  checkSequenceSize (left.size + right.size)
  return .bytes (left ++ right)

end Silmaril.Languages.Starlark.Lists.BinaryConcat
