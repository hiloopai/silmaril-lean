module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs
public import Silmaril.Formats.Tokenization.Bitstream.Defs

@[expose] public section
namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Tokenization

open Silmaril.Formats.Tokenization.Bitstream

/-- Consume a requested term using the existing BLC prefix parser, checking its identity. -/
def consume (term : Term) (input : Bits) : Option Bits := do
  let (parsed, rest) ← parsePrefix input
  if parsed = term then some rest else none

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Tokenization
