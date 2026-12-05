module

public import Silmaril.Languages.Rust.Syntax.Items
public import Silmaril.Languages.Rust.Syntax.Range
import Silmaril.Languages.Rust.Frontend.SelectedRange
import Silmaril.Languages.Rust.Grammar.Items
import Silmaril.Languages.Rust.Grammar.Parser
import Silmaril.Languages.Rust.Token.Group
import Silmaril.Languages.Rust.Token.Lex

/-! Complete, typed entry points into the existing Rust source fragment. -/

public section

namespace Silmaril.Languages.Rust.Quotation

/-- Each production selects a specific existing AST carrier and parser entry. -/
inductive Production where
  | file
  | item
  | expr
  | stmt
  | ty
  | pat
  | rangeExpr

@[expose] def Production.Result : Production → Type
  | .file => File
  | .item => Decorated Item
  | .expr => Expr
  | .stmt => Stmt
  | .ty => Ty
  | .pat => Pattern
  | .rangeExpr => RangeEnabledExpr

private def finish {α : Type} (parsed : Except Diagnostic (α × List TokenTree)) :
    Except Diagnostic α := do
  let (value, rest) ← parsed
  match rest with
  | [] => return value
  | first :: _ => throw ⟨.parse, .trailingInput, first.span, none, "trailing input"⟩

private def parseStmt (stream : TokenStream) : Except Diagnostic Stmt := do
  -- Use the same source-sized budget as the legacy delegate in the selected block parser.
  let entry ← Grammar.Parser.legacyBlockEntryPrefix (8 * stream.eofByte + 15)
    stream.eofByte stream.trees
  match entry with
  | .inr result => finish (.ok result)
  | .inl tail =>
    let span := tail.elim ⟨stream.eofByte, stream.eofByte⟩ (·.span)
    throw ⟨.parse, .expected, span, none, "expected a statement (a block tail is an expression)"⟩

/-- Parse exactly one production. Offsets refer to `source` in UTF-8 bytes.
The statement entry accepts one legacy block statement, including a written
semicolon where the block grammar requires one. -/
def parse : (production : Production) → String → Except Diagnostic production.Result
  | .file, source => Frontend.parseFile source
  | .expr, source => Frontend.parseExpr source
  | .rangeExpr, source => Frontend.parseExprWith .ranges source
  | .item, source => do
    let stream ← (lex source).bind group
    finish (Grammar.parseItemPrefix stream.eofByte stream.trees)
  | .stmt, source => do
    parseStmt (← (lex source).bind group)
  | .ty, source => do
    let stream ← (lex source).bind group
    finish (Grammar.parseTyPrefix stream.eofByte stream.trees)
  | .pat, source => do
    let stream ← (lex source).bind group
    finish (Grammar.Parser.patternPrefix stream.eofByte stream.trees)

end Silmaril.Languages.Rust.Quotation
