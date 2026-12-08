module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemPlainFuncSource

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

theorem memChars (i : Nat) :
    (Convert.memName i).toList = 'm' :: '_' :: Nat.toDigits 10 i :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.memChars i

theorem digit (i : Nat) (d : Char) (h : d ∈ Nat.toDigits 10 i) : idCont d = true ∧ d.toNat < 128 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.digit i d h

theorem memIdent (i : Nat) (c : Char) (hc : idCont c = false) :
    IdentOk (Convert.memName i) c = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.memIdent i c hc

theorem Before.then {xs ys : List Char} {ks ls : List Token} {c d : Char}
    (h : Before xs ks c) (g : Before ys ls d) (hfirst : ys.head? = some c := by rfl) :
    Before (xs ++ ys) (ks ++ ls) d :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.thenBefore h g hfirst

theorem ident (w : String) (c : Char) (hw : IdentOk w c = true) :
    Before w.toList [.ident w] c :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.ident w c hw

theorem fixed (b : Char) (bs : List Char) (t : Token) (c : Char)
    (ok : (String.ofList (b :: bs), t) ∈ fixedTokens ∧ PlainStart b = true ∧
      (bs ++ [c]).head?.getD c ≠ '\\' ∧ NoLonger (b :: bs) c = true ∧
      IdentShort (b :: bs) c = true ∧ t ≠ .eof) :
    Before (b :: bs) [t] c :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.fixed b bs t c ok

theorem fn_cursor (a : Wasm.AddrType) (tokens : List Token) (wax : Instr Loc)
    (budget : Nat) (hbody : BodyCursor budget tokens wax) :
    FieldSeqParse.FieldCursor (fnKinds a tokens) (budget + 5) (MemPlainFunc.fnDecl a wax) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.fn_cursor a tokens wax budget hbody

/-- Render and parse the ordered fields, given just the singleton statement's source contracts. -/
theorem readback (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (wax : Instr Loc)
    (text : String) (tokens : List Token) (c : Char) (hc : c ≠ ' ' ∧ c ≠ '\t')
    (hhead : text.toList.head? = some c) (hascii : ∀ c ∈ text.toList, c.toNat < 128)
    (hlex : Before text.toList tokens ';') (budget : Nat) (hbudget : budget ≤ tokens.length + 1)
    (hparse : BodyCursor budget tokens wax)
    (hrender : Render.stmts 1 [wax] = .ok ("    " ++ text ++ ";\n")) :
    ∃ s p, Render.render (MemPlainFunc.ast ms a wax) = .ok s ∧ parseString s = .ok p ∧
      relocModule Loc.dummy p = MemPlainFunc.ast ms a wax :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource.readback ms a wax text tokens c hc
    hhead hascii hlex budget hbudget hparse hrender

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainFuncSource
