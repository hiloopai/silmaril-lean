module

public import Silmaril.Languages.Rust.Grammar.Items
import Silmaril.Languages.Rust.Token.Group
import Silmaril.Languages.Rust.Token.Lex

namespace Silmaril.Languages.Rust.Frontend

/-- Group and parse a complete source with the selected generalized item entry. -/
public def parseGeneralizedItemFile (source : String) : Except Diagnostic GeneralizedItemFile := do
  let stream ← group (← lex source)
  Grammar.parseGeneralizedItemFile stream

end Silmaril.Languages.Rust.Frontend
