module

public import Silmaril.Languages.Rust.Syntax.Defs
public import Silmaril.Languages.Rust.Grammar.AttributedFile
import Silmaril.Languages.Rust.Grammar.Defs
import Silmaril.Languages.Rust.Token.Group
import Silmaril.Languages.Rust.Token.Lex

/-! # Rust 2024 v1 source frontend -/

namespace Silmaril.Languages.Rust.Frontend

private def tokenize (source : String) : Except Diagnostic TokenStream :=
  (lex source).bind group

/-- Parse a complete file in the Rust 2024 v1 source fragment. Diagnostics
retain their originating stage and half-open UTF-8 byte spans in `source`. -/
public def parseFile (source : String) : Except Diagnostic File :=
  (tokenize source).bind Grammar.parseFile

/-- Parse file-leading inner attributes and per-function outer attributes in the
Rust 2024 v1 fragment. Token and diagnostic ranges refer to the input source. -/
public def parseAttributedFile (source : String) : Except Diagnostic AttributedFile :=
  (tokenize source).bind Grammar.parseAttributedFile

/-- Parse one complete expression in the same source fragment, with the same
diagnostic contract as `parseFile`. -/
public def parseExpr (source : String) : Except Diagnostic Expr :=
  (tokenize source).bind Grammar.parseExpr

end Silmaril.Languages.Rust.Frontend
