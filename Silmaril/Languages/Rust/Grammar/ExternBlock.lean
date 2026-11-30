module

public import Silmaril.Languages.Rust.Grammar.ExternBlock.Parser
import Silmaril.Languages.Rust.Grammar.Parser

/-! # Standalone Rust 2024 extern-block grammar -/

namespace Silmaril.Languages.Rust.Grammar

/-- Parse one undecorated extern block with the shared Rust identifier and
type grammar, leaving all following siblings untouched. -/
public def parseExternBlockPrefix (eofByte : Nat) (trees : List TokenTree) :
    Except Diagnostic (ExternBlock × List TokenTree) :=
  parseExternBlockPrefixWith Parser.externMemberParsers eofByte trees

end Silmaril.Languages.Rust.Grammar
