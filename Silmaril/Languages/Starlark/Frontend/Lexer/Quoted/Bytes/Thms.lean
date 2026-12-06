module

public import Silmaril.Languages.Starlark.Frontend.Lexer.Quoted.Bytes.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Frontend.QuotedBytes

public section

namespace Silmaril.Languages.Starlark.Frontend.Quoted

theorem byteEscapes_iff (input : List Char) (out : Except EscapeError (List UInt8 × List Char)) :
    ByteEscapes input out ↔ byteEscape input = out :=
  Proofs.Languages.Starlark.Frontend.QuotedBytes.byteEscapes_iff input out

theorem decodesBytes_iff (raw : Bool) (input : List Char) (out : Except EscapeError (Array UInt8)) :
    DecodesBytes raw input out ↔ decodeBytes raw input = out :=
  Proofs.Languages.Starlark.Frontend.QuotedBytes.decodesBytes_iff raw input out

end Silmaril.Languages.Starlark.Frontend.Quoted
