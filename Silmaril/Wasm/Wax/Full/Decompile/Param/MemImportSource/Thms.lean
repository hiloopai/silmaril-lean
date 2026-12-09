module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemImportSource

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportSource

open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open MemImportParse

/-- Production lexing of the independent spelling. Only the local identifier needs a
lexical condition; both external names are arbitrary bytes escaped by `Render.stringLit`. -/
theorem lex_memImport (md nm : List UInt8) (x : String) (a : AddrType) (lo : UInt64)
    (hi : Option UInt64) (hx : FieldRoundTrip.IdentOk x ':' = true) :
    ∃ ts, lex (text md nm x a lo hi).toUTF8 = .ok ts ∧
      KL ts = (memImportSeg md nm x a lo hi).toks ++ [.eof] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemImportSource.lex_memImport md nm x a lo hi hx

/-- No tokenization or fuel premise. For the generated name `m_0`, `hx` is decidable
by reduction. This says nothing about validity of the limits or compilation. -/
theorem parseString_memImport (md nm : List UInt8) (x : String) (a : AddrType) (lo : UInt64)
    (hi : Option UInt64) (hx : FieldRoundTrip.IdentOk x ':' = true) :
    ∃ p, parseString (text md nm x a lo hi) = .ok p ∧
      relocModule Loc.dummy p = [(memImportSeg md nm x a lo hi).target] := by
  obtain ⟨ts, hl, hk⟩ := lex_memImport md nm x a lo hi hx
  simpa only [parseString, parseBytes, hl] using parseTokens_memImport md nm x a lo hi hk

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportSource
