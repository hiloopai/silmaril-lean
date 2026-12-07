module

import Silmaril.Formats.SExp.EncodingWatFullLexer
import Silmaril.Wasm.Wax.Full.Compile.Text.Escape.Defs
meta import Silmaril.Formats.SExp.EncodingWatFullLexer
meta import Silmaril.Wasm.Wax.Full.Compile.Text.Escape.Defs

/-! # Executable regression tests: quoted names through the full lexer

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `QuoteLexFull.lexFull_quote`. Each name is rendered by Wax's `Escape.quote`
and lexed by the production full lexer `lexGoFull` with `)` after it. The result is the string
atom of the name's exact UTF-8 bytes, then `)`. The names cover:
* plain ASCII;
* non-ASCII text (readable mode, raw multi-byte characters);
* a quote and a backslash (readable escapes);
* a tab, a newline and a carriage return (readable escapes);
* DEL and a control character mixed with non-ASCII text (hex mode, `\hh` for every byte,
  multi-byte characters included).

The character lexer `lexGo` rejects the escaped spellings, which is why the full lexer is the
one used. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.QuoteLexFullTests

meta section

open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Wasm.Wax.Full.Escape

def lexName (s : String) : Option (List Tok) :=
  let cs := (quote s).toList ++ [')']
  lexGoFull .core3 (cs.length + 1) cs

def ok (s : String) : Bool :=
  lexName s == some [.atom (.str s.toUTF8.data.toList), .rp]

def names : List String :=
  ["run", "é名", "a\"b\\c", "tab\tnl\ncr\r", "del\x7f", "x\x01é名"]

#guard names.all ok

-- The hex mode is really taken for the last two names, and the readable mode for the others.
#guard (quote "del\x7f").toList.contains 'x' == false
#guard quote "x\x01é名" == "\"\\78\\01\\c3\\a9\\e5\\90\\8d\""
#guard quote "a\"b\\c" == "\"a\\\"b\\\\c\""

-- The character lexer does not read the escaped spellings.
#guard (lexGo .core3 20 ((quote "a\"b").toList ++ [')'])).isNone

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.QuoteLexFullTests
