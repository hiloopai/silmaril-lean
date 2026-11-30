module
public import Silmaril.Formats.Lemon.Semantics.Execution.Defs
public import Silmaril.Formats.Lemon.Runtime.Execution.Sequence.Defs

@[expose] public section
namespace Silmaril.Formats.Lemon.Semantics

open Table (Key RuleId)
open Table.Runtime (PushControl PushTable)
open Silmaril.Formats.Lemon.Runtime (CompleteReport Parser PushReport TokenCall runComplete)

variable {T : Type}

def Token.call (token : Token T) : TokenCall Key (Token T) Unit :=
  ⟨.terminal (.token token.name), token, ()⟩

def runCompleteSyntax (table : PushTable) (capacity fuel : Nat) (eof : T)
    (tokens : List (Token T)) (parser : Parser Unit Unit PushControl Key (Tree T)) :
    CompleteReport Unit Unit PushControl Key RuleId (Tree T) Unit (Look T × Tree T) :=
  runComplete (table.machine Tree.leaf) (syntaxHooks table) capacity fuel ⟨"", eof⟩ ()
    (tokens.map Token.call) parser ()

def SyntaxReport.ofPush
    (report : PushReport Unit Unit PushControl Key RuleId (Tree T) Unit (Look T × Tree T)) :
    SyntaxReport T :=
  ⟨report.halt, report.state.stack, report.world, report.events⟩

end Silmaril.Formats.Lemon.Semantics
