module

public import Init.Data.List.Basic
public import Init.Data.UInt

@[expose] public section

namespace Silmaril.Formats.Tokenization
universe u

/-- Concatenate the literal spellings emitted by a total encoder. -/
def encodeList {Token : Type u} (encode : Token → List UInt8) (tokens : List Token) :
    List UInt8 :=
  tokens.flatMap encode

end Silmaril.Formats.Tokenization
