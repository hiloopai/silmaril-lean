module

public import Silmaril.Wasm.Wax.Full.LexInt.RunSeg.Defs

@[expose] public section

/-! # Statement runs for the lexer lane

A rendered function body is a run of statements, one per line at indentation one:
```
    s₁;
    s₂;
    …
```
A `LexStmt` is one statement's printed text, without its `;`, and its expected token kinds.
`StmtLex s` is what the run lemma needs of it:

* its text starts with a scalar other than a space or tab;
* its text is ASCII;
* wherever the text occurs followed by `;`, production `Lex.run` reads it as one run segment of
  kinds `s.kinds`.

`stmtsLit s ss` is the run's text after the first statement's indentation, up to (not
including) the last `;`. `stmtsKinds s ss` is its token kinds: the statements' kinds separated by
`;`.
-/

namespace Silmaril.Wasm.Wax.Full.LexInt

open Silmaril.Wasm.Wax.Full

/-- One statement's printed text (without `;`) and token kinds. -/
structure LexStmt where
  text : List Char
  kinds : List Token

/-- The lexer facts a statement must provide. -/
def StmtLex (s : LexStmt) : Prop :=
  (∃ c r, s.text = c :: r ∧ c ≠ ' ' ∧ c ≠ '\t') ∧ (∀ c ∈ s.text, c.toNat < 128) ∧
    ∀ (src : LexSource) (pre post : List Char), src.chars.toList = pre ++ s.text ++ ';' :: post →
      ∃ n, RunSeg src pre.length (pre.length + s.text.length) n s.kinds

/-- The run's text after the first indentation, before the last `;`. -/
def stmtsLit (s : LexStmt) (ss : List LexStmt) : List Char :=
  s.text ++ ss.flatMap fun e => ";\n    ".toList ++ e.text

/-- The run's token kinds before the last `;`. -/
def stmtsKinds (s : LexStmt) (ss : List LexStmt) : List Token :=
  s.kinds ++ ss.flatMap fun e => .semi :: e.kinds

end Silmaril.Wasm.Wax.Full.LexInt
