module

public import Silmaril.Languages.Rust.Grammar.LocalBlock.Defs
import Silmaril.Languages.Rust.Token.Group
import Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust.Frontend

/-- Group and parse a complete source slice containing one selected block.
This entry is not called from the ordinary frontend or Cell lowering. -/
public def parseSelectedLocalBlock (source : String) : Except Diagnostic LocalBlock := do
  let stream ← group (← lex source)
  Grammar.parseSelectedLocalBlock stream

end Silmaril.Languages.Rust.Frontend
