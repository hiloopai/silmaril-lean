module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse.Defs
public import Silmaril.Wasm.Wax.Full.LexInt.TextSeq.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps

/-! # Field round-trip contracts: render, lex, parse

`FieldRT s text` bundles what one module field needs for an end-to-end source round trip:
* production `Render.field` prints the segment's target as `text`;
* `text` is ASCII;
* `text` is a context-free lexer segment (`TextSeg`) to the segment's token kinds;
* the segment is a parser segment (`FieldSeg.Ok`).

`IdentOk w c` is the decidable condition under which the production lexer reads the identifier
`w` as one `IDENT w` token when the next scalar is `c`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Lex Silmaril.Wasm.Wax.Full.LexInt
open Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps
open Silmaril.Wasm.Wax.Full.Decompile.Param.FieldSeqParse
open Silmaril.Wasm.Wax.Full.Decompile.Param.ImportFieldParse
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- The identifier `w`, followed by `c`, lexes as one identifier token. -/
def IdentOk (w : String) (c : Char) : Bool :=
  match w.toList with
  | c0 :: rest => PlainStart c0 && idStart c0 && rest.all idCont &&
      (c0 :: rest).all (fun d => decide (d.toNat < 128)) &&
      !((fixedTokens.map (·.1)).contains w) && NoLonger (c0 :: rest) c &&
      (rest ++ [c]).head?.getD c != '\\' && !idCont c
  | [] => false

/-- **The round-trip contract of one field.** -/
def FieldRT (s : FieldSeg) (text : String) : Prop :=
  Render.field s.target.desc = .ok text ∧ (∀ c ∈ text.toList, c.toNat < 128) ∧
    TextSeg text s.toks ∧ s.Ok

/-- The rendered function import `import "m" fn f: t;` and its newline. -/
def fnImportText (m : List UInt8) (f t : String) : String :=
  "import " ++ Render.stringLit m ++ " " ++ "fn" ++ " " ++ f ++ ": " ++ t ++ ";\n"

/-- `let` or `const`, as text. -/
def mutText (isMut : Bool) : String := if isMut then "let" else "const"

/-- The rendered global import `import "m" let|const g: T;` and its newline. -/
def globalImportText (m : List UInt8) (isMut : Bool) (g : String) (T : SType) : String :=
  "import " ++ Render.stringLit m ++ " " ++ mutText isMut ++ " " ++ g ++ ": " ++ T.name ++ ";\n"

end Silmaril.Wasm.Wax.Full.Decompile.Param.FieldRoundTrip
