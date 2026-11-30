module

public import Silmaril.ProofFormats.DaslSyntax.Defs
public import Silmaril.ProofFormats.ProblemRepresentation.Concrete.Defs

@[expose] public section

namespace Silmaril.ProofFormats.ProblemRepresentation.Dasl

open Silmaril.Formats.Dasl (Value)
open Silmaril.Logic.Smt (SE)
open Silmaril.Logic.Smt.Lra.Script (Sentence decodeForms?)

/-- Use the existing expanded DASL S-expression convention for a sequence of
command forms. The typed script decoder still checks the resulting commands. -/
def decodeSmt? (value : Value) : Option Sentence := do
  let .list forms ← DaslSyntax.read value | none
  decodeForms? forms

end Silmaril.ProofFormats.ProblemRepresentation.Dasl
