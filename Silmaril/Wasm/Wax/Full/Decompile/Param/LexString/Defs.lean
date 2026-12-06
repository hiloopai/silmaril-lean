module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Escape.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LexString

open Silmaril.Wasm.Wax.Full

/-- A quoted scalar body with arbitrary text following its closing quote. -/
def quoted (body suffix : List Char) : List Char := '"' :: body ++ '"' :: suffix

/-- The body spelling that writes every byte as the production `\xHH` escape. -/
def hexByte (b : UInt8) : List Char :=
  ['\\', 'x', Escape.hexDigit (b.toNat / 16), Escape.hexDigit (b.toNat % 16)]

/-- The body spelling that writes every byte as a production hexadecimal escape. -/
def hexBody (bytes : List UInt8) : List Char := bytes.flatMap hexByte

end Silmaril.Wasm.Wax.Full.Decompile.Param.LexString
