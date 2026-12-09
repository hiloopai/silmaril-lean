module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemImportParse

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportParse

open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open FieldSeqParse

/-- Includes the `moduleField` cursor at any position with any suffix, and the token
bound required to compose it with other fields. No constraints on token locations. -/
theorem memImportSeg_ok (md nm : List UInt8) (x : String) (a : AddrType) (lo : UInt64)
    (hi : Option UInt64) : (memImportSeg md nm x a lo hi).Ok :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemImportParse.memImportSeg_ok md nm x a lo hi

/-- The singleton module uses production fuel. Only the token kinds are prescribed;
this is not a claim that a particular source string lexes to them. -/
theorem parseTokens_memImport {ts : Array LToken} (md nm : List UInt8) (x : String)
    (a : AddrType) (lo : UInt64) (hi : Option UInt64)
    (h : KL ts = (memImportSeg md nm x a lo hi).toks ++ [.eof]) :
    ∃ p, parseTokens ts = .ok p ∧
      relocModule Loc.dummy p = [(memImportSeg md nm x a lo hi).target] := by
  apply parseTokens_fieldSeq (segs := [memImportSeg md nm x a lo hi])
  · simpa [segsToks] using h
  · simpa using memImportSeg_ok md nm x a lo hi

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportParse
