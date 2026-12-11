module

public import Silmaril.Logic.Lem.Surface.Parser.Types.Defs

/-! # Contexts in which a production cannot be extended -/

@[expose] public section
namespace Silmaril.Logic.Lem.Surface.Parser
open Lexer

/-- A real EOF token or a symbol outside the listed continuations.
This condition excludes names, variables, literals and backend tokens. -/
def Delimited (ts : Array Token) (i : Nat) (continuations : List String) : Prop :=
  (∃ s, At ts i .eof s) ∨ ∃ op, SymbolAt ts i op ∧ op ∉ continuations

def TypeEnd (ts : Array Token) (i : Nat) : Prop :=
  Delimited ts i [".", "(", "_", "*", "->"]

end Silmaril.Logic.Lem.Surface.Parser
