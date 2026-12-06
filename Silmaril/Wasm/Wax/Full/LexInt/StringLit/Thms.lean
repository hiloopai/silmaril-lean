module

public import Silmaril.Wasm.Wax.Full.LexInt.StringLit.Defs
public import Silmaril.Wasm.Wax.Full.Lex.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.StringLit

/-! # The production lexer reads a rendered string literal back

For every byte list `bytes`, the decompiler's printer `Render.stringLit bytes` writes `"`, one
`chunk` per byte, and `"` (`stringLit_toList`). A chunk is the byte itself when it is printable
ASCII other than `"` and `\`, and `\xHL` otherwise: quotes, backslashes, control bytes, `DEL` and
every byte of a non-ASCII UTF-8 sequence take the escape branch.

The production lexer reads the literal back as exactly `bytes`:

* `string_chunk`: per byte. At the start of `chunk b`, with any scalars before (`pre`) and after
  (`post`), the string sub-lexer `Lex.string` pushes `b` and moves past the chunk;
* `string_body`: the chunks of `bytes` followed by the closing quote are read as `bytes`;
* `step_stringLit`: at any scalar index `pre.length` where `Render.stringLit bytes` starts,
  followed by any scalars `post`, `Lex.step` emits one `STRING bytes` token spanning the literal;
* `run_stringLit`: the same inside `Lex.run`, consuming exactly one unit of fuel;
* `lex_stringLit`: `lex` of the literal alone, with byte locations.

The premises are explicit. The source's decoded scalars are `pre ++ literal ++ post`. The token's
location is `src.loc` of the scalar range, i.e. byte offsets as decoding recorded them;
`stringLit_ascii` shows the literal itself is ASCII, so it adds exactly its length in bytes.
`Lex.run` needs one unit of fuel for the token. `step_stringLit_utf8` is the case of an export
name, `Render.stringLit name.toUTF8.toList`, which reads back as `name.toUTF8.toList`.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.LexInt.StringLit

open Silmaril.Wasm.Wax.Full

/-! ## The printer -/

/-- The printed literal is `"`, the chunks of the bytes, `"`. -/
theorem stringLit_toList (bytes : List UInt8) :
    (Render.stringLit bytes).toList = '"' :: body bytes ++ ['"'] :=
  Proofs.Wasm.Wax.Full.LexInt.StringLit.stringLit_toList bytes

/-- The printed literal is two quotes longer than its body. -/
theorem stringLit_length (bytes : List UInt8) :
    (Render.stringLit bytes).length = (body bytes).length + 2 :=
  Proofs.Wasm.Wax.Full.LexInt.StringLit.stringLit_length bytes

/-- Every scalar of a printed literal is ASCII. -/
theorem stringLit_ascii (bytes : List UInt8) :
    ∀ c ∈ (Render.stringLit bytes).toList, c.toNat < 128 :=
  Proofs.Wasm.Wax.Full.LexInt.StringLit.stringLit_ascii bytes

/-! ## The lexer -/

/-- **One chunk**, verbatim or `\xHL`: `Lex.string` pushes the byte and moves past the chunk,
whatever precedes and follows it. -/
theorem string_chunk {src : LexSource} {pre post : List Char} (b : UInt8) (acc : Array UInt8)
    (h : src.chars.toList = pre ++ chunk b ++ post) :
    Lex.string src pre.length acc =
      Lex.string src (pre.length + (chunk b).length) (acc.push b) :=
  Proofs.Wasm.Wax.Full.LexInt.StringLit.string_chunk b acc h

/-- **The body and closing quote** are read back as the bytes. -/
theorem string_body {src : LexSource} (bytes : List UInt8) (pre post : List Char)
    (acc : Array UInt8) (h : src.chars.toList = pre ++ body bytes ++ '"' :: post) :
    Lex.string src pre.length acc =
      .ok (acc ++ bytes.toArray, pre.length + (body bytes).length + 1) :=
  Proofs.Wasm.Wax.Full.LexInt.StringLit.string_body bytes pre post acc h

/-- **The `STRING` step** at any scalar index, with any suffix. -/
theorem step_stringLit {src : LexSource} {pre post : List Char} (bytes : List UInt8)
    (h : src.chars.toList = pre ++ (Render.stringLit bytes).toList ++ post) :
    Lex.step src pre.length =
      .ok (some ⟨.string bytes,
        src.loc pre.length (pre.length + (Render.stringLit bytes).length)⟩,
        pre.length + (Render.stringLit bytes).length) :=
  Proofs.Wasm.Wax.Full.LexInt.StringLit.step_stringLit bytes h

/-- **An export name** printed from its UTF-8 bytes reads back as those bytes. -/
theorem step_stringLit_utf8 {src : LexSource} {pre post : List Char} (name : String)
    (h : src.chars.toList = pre ++ (Render.stringLit name.toUTF8.toList).toList ++ post) :
    Lex.step src pre.length =
      .ok (some ⟨.string name.toUTF8.toList,
        src.loc pre.length (pre.length + (Render.stringLit name.toUTF8.toList).length)⟩,
        pre.length + (Render.stringLit name.toUTF8.toList).length) :=
  step_stringLit _ h

/-- **One `Lex.run` step** over the literal, consuming one unit of fuel. -/
theorem run_stringLit {src : LexSource} {pre post : List Char} (bytes : List UInt8) (fuel : Nat)
    (acc : Array LToken)
    (h : src.chars.toList = pre ++ (Render.stringLit bytes).toList ++ post) :
    Lex.run src (fuel + 1) pre.length acc =
      Lex.run src fuel (pre.length + (Render.stringLit bytes).length)
        (acc.push ⟨.string bytes,
          src.loc pre.length (pre.length + (Render.stringLit bytes).length)⟩) :=
  Proofs.Wasm.Wax.Full.LexInt.StringLit.run_stringLit bytes fuel acc h

/-- **The literal alone**, through decoding: its `STRING` token and `eof`, at byte offsets. -/
theorem lex_stringLit (bytes : List UInt8) :
    lex (Render.stringLit bytes).toUTF8 =
      .ok #[⟨.string bytes, ⟨0, (Render.stringLit bytes).length⟩⟩,
        ⟨.eof, ⟨(Render.stringLit bytes).length, (Render.stringLit bytes).length⟩⟩] :=
  Proofs.Wasm.Wax.Full.LexInt.StringLit.lex_stringLit bytes

end Silmaril.Wasm.Wax.Full.LexInt.StringLit
