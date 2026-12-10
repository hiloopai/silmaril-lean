module

public import Silmaril.Logic.Lem.Surface.Parser.Expressions.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Boundary.Defs

/-! # Contexts for application and expression parsing -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser

def applicationContinuations : List String :=
  [".", ".[", "(", "[", "[|", "{", "<|", "begin", "match", "function", "do"]

/-- EOF or a symbol that cannot continue a path, a field or an application. -/
def ApplicationEnd (ts : Array Lexer.Token) (j : Nat) : Prop :=
  Delimited ts j applicationContinuations

/-- Right-extending forms cannot continue an existing expression by application. -/
def ExprEnd (ts : Array Lexer.Token) (j : Nat) : Prop :=
  ApplicationEnd ts j ∧ InfixStop ts j 1

end Silmaril.Logic.Lem.Surface.Parser
