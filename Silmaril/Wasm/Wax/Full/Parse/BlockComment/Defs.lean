module

public import Silmaril.Wasm.Wax.Full.Parse.Fields.Thms

/-! # Nested block comments in Full Wax

The two delimiters take priority over individual scalars, including inside
quote-like text. See [Wax v0.3.0, `comment_rec`](https://github.com/ocsigen/wax/blob/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047/src/lib-wax/lexer.ml#L66-L89).
The parser skips this trivia. Upstream also records its text for formatting
and adds a closing-delimiter hint to the diagnostic.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Parse.BlockComment

/-- Exactly the scalars consumed after the opener, through the matching close.
`d` counts open levels in addition to the outermost one. The lookahead in
`scalar` prevents splitting either delimiter, even across a proposed boundary. -/
inductive Closes : Nat → List Char → Prop where
  | last : Closes 0 ['*', '/']
  | push {d rest} : Closes (d+1) rest → Closes d ('/' :: '*' :: rest)
  | pop {d rest} : Closes d rest → Closes (d+1) ('*' :: '/' :: rest)
  | scalar {d c rest} (noClose : c = '*' → rest.head? ≠ some '/')
      (noOpen : c = '/' → rest.head? ≠ some '*') :
      Closes d rest → Closes d (c :: rest)

/-- A finite prefix of production steps on the original source. Both ends
are scalar cursors. The prefix can stop before an error, or just before EOF.
This adapter accepts any local token proof and leaves `Fields.Lexemes` intact. -/
inductive Steps (src : LexSource) : Nat → Nat → List LToken → Prop where
  | done {i} : Steps src i i []
  | skip {i j k ts} : i < j → Lex.step src i = .ok (none, j) →
      Steps src j k ts → Steps src i k ts
  | emit {i j k} {t : LToken} {ts} : i < j → t.tok ≠ .eof → Lex.step src i = .ok (some t, j) →
      Steps src j k ts → Steps src i k (t :: ts)

end Silmaril.Wasm.Wax.Full.Parse.BlockComment
