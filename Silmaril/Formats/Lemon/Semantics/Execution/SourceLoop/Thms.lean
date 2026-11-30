module
public import Silmaril.Formats.Lemon.Semantics.Execution.SourceLoop.Defs
import Silmaril.Proofs.Formats.Lemon.SequenceSyntax

namespace Silmaril.Formats.Lemon.Semantics

open Table (Key)
open Table.Runtime (PushControl PushTable)
open Silmaril.Formats.Lemon.Runtime (Parser)

/-- The complete source-loop driver's syntax interpretation has the same
halt, stack and events as the grammar runner, including on early stops. -/
public theorem runCompleteSyntax_eq_run {T : Type} (table : PushTable) (capacity fuel : Nat)
    (eof : T) (tokens : List (Token T)) (parser : Parser Unit Unit PushControl Key (Tree T))
    (fit : parser.stack.length + 1 ≤ capacity) :
    SyntaxReport.ofPush (runCompleteSyntax table capacity fuel eof tokens parser).summary =
      run table capacity fuel eof tokens parser.stack :=
  Proofs.Formats.Lemon.SequenceSyntax.runCompleteSyntax_eq_run table capacity fuel eof tokens parser fit

end Silmaril.Formats.Lemon.Semantics
