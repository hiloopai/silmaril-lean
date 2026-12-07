module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstLine.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSource
public import Silmaril.Formats.SExp.WatRender.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatConstLine

/-! # A float constant's Wax text line: printed, lexed and parsed, both widths

These are instruction-level consumers of the shared spelling interfaces (`FloatSpellingReader`,
`FloatSpellingPrinter`). They have no premise and hold for **any** `t : FloatType`,
`b : BitVec t.width` and depth `d ≤ 20`. The constant is `fconst t b`, i.e.
`T.const <spelling t b>`.

* `flatAt_fconst`: the constant is a `FlatAt` line, so Wax's `.plain` printer emits it as one flat
  line.
* `renderInstrs_fconst`: production `Wat.renderInstrs [.const (fconst t b)] d` is exactly
  `lineText d t b`.
* `lex_fconst`: the production lexer reads that line, before any lexable rest, as the two symbol
  atoms `fconstKw t` and `spelling t b`.
* `plain_fconst`: the production source parser's `Source.plain?` reads those two atoms as exactly
  `.floatConst t b`, then the rest.

No module, template, elaboration or lowering statement is made. A module read-back composes these
with its own header and shell lemmas.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstLine

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat Silmaril.Wasm.Wax.Full.Target
open Silmaril.Formats.SExpEncoding.Wat.Render

theorem flatAt_fconst (d : Nat) (hd : d ≤ 20) (t : FloatType) (b : BitVec t.width) :
    FlatAt d (.const (fconst t b)) (floatWords (.const (fconst t b))) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatConstLine.flatAt_fconst d hd t b

theorem renderInstrs_fconst (d : Nat) (hd : d ≤ 20) (t : FloatType) (b : BitVec t.width) :
    Wat.renderInstrs [.const (fconst t b)] d = .ok (lineText d t b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatConstLine.renderInstrs_fconst d hd t b

theorem lex_fconst (d : Nat) (hd : d ≤ 20) (t : FloatType) (b : BitVec t.width)
    (R : Chars) (ts : List Tok) (M : Nat) (hR : ∀ m ≥ M, lexGo .core3 m R = some ts) :
    ∀ m ≥ M + (lineText d t b).length,
      lexGo .core3 m ((lineText d t b).toList ++ R) =
        some (elemToks [.atom (.sym (fconstKw t)), .atom (.sym (FloatSpellingPrinter.spelling t b))]
          ++ ts) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatConstLine.lex_fconst d hd t b R ts M hR

theorem plain_fconst (I : Text.Core.IdCtx) (t : FloatType) (b : BitVec t.width) (rest : List SExp) :
    ((Binaryen.Toolkit.Wat.Source.plain? I (.atom (.sym (fconstKw t)) ::
      .atom (.sym (FloatSpellingPrinter.spelling t b)) :: rest)).map
      fun p => (p.instruction, p.rest)) = some (.floatConst t b, rest) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatConstLine.plain_fconst I t b rest

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatConstLine
