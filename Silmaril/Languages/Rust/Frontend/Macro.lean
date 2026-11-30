module

public import Silmaril.Languages.Rust.Grammar.MacroInvocation
import Silmaril.Languages.Rust.Token.Group
import Silmaril.Languages.Rust.Token.Lex

/-! # Standalone raw-source and grouped-prefix macro invocation APIs -/

namespace Silmaril.Languages.Rust.Frontend

/-- Parse one bare invocation, leaving all following siblings, including any
semicolon. `eofByte` is the end of the sibling list's source region. -/
public def parseMacroInvocationPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (MacroInvocation × List TokenTree) :=
  Grammar.parseBareMacroInvocationPrefix eofByte trees

/-- Lex and group a source string using the existing source profile, then parse
one complete invocation. Every significant sibling after the closing delimiter
is trailing input, including a semicolon. Lexing and grouping diagnostics
retain their original spans. -/
public def parseMacroInvocation (source : String) : Except Diagnostic MacroInvocation := do
  let stream ← (lex source).bind group
  let (invocation, rest) ← parseMacroInvocationPrefix stream.eofByte stream.trees
  match rest with
  | [] => return invocation
  | extra :: _ => throw ⟨.parse, .trailingInput, extra.span, none, "trailing input after macro invocation"⟩

end Silmaril.Languages.Rust.Frontend
