module

public import Silmaril.Logic.Lem.Surface.Parser.Patterns.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Boundary.Defs

/-! # A sufficient stopping context for Lem patterns -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser

/-- Exclude continuations of a dotted name, numeric pattern, application or cons. -/
def PatternEnd (ts : Array Lexer.Token) (i : Nat) : Prop :=
  Delimited ts i [".", "+", "_", "(", "<|", "[", "[|", "::"]

end Silmaril.Logic.Lem.Surface.Parser
