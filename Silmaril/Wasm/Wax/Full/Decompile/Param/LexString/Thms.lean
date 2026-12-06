module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LexString.Defs
public import Silmaril.Wasm.Wax.Full.Lex.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLexString

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LexString

open Silmaril.Wasm.Wax.Full

theorem string_hexByte {src : LexSource} {pre tail : List Char} {b : UInt8}
    {acc : Array UInt8}
    (h : src.chars.toList = pre ++ hexByte b ++ tail) :
    Lex.string src pre.length acc = Lex.string src (pre.length + 4) (acc.push b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LexString.string_hexByte h

theorem string_hexBody {src : LexSource} {pre suffix : List Char} {bytes : List UInt8}
    {acc : Array UInt8}
    (h : src.chars.toList = pre ++ hexBody bytes ++ '"' :: suffix) :
    Lex.string src pre.length acc =
      .ok (acc ++ bytes.toArray, pre.length + (hexBody bytes).length + 1) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LexString.string_hexBody h

theorem step_quoted {src : LexSource} {pre body suffix : List Char} {bytes : List UInt8}
    (h : src.chars.toList = pre ++ quoted body suffix)
    (hall : body.all Lex.isStringChar = true)
    (hbytes : body.flatMap Lex.utf8Bytes = bytes) :
    Lex.step src pre.length =
      .ok (some ⟨.string bytes, src.loc pre.length (pre.length + body.length + 2)⟩,
        pre.length + body.length + 2) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.LexString.step_quoted h hall hbytes

end Silmaril.Wasm.Wax.Full.Decompile.Param.LexString
