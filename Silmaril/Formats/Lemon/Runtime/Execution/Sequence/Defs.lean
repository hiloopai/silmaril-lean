module
public import Silmaril.Formats.Lemon.Runtime.Execution.Defs

/-! Successive explicit pushes and the stopping discipline for a complete
token stream with a distinguished EOF call. -/
@[expose] public section
namespace Silmaril.Formats.Lemon.Runtime

variable {C A K S R T V W O : Type}

abbrev PushReport (C A K S R V W O : Type) := Report (Parser C A K S V) W S R O

/-- Replay exactly the supplied calls, with a separate fuel and extra
argument for each call. The caller controls the length of this replay. -/
def runPushes (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O) (capacity : Nat) :
    List (Nat × Input S T × A) → Parser C A K S V → W → List (PushReport C A K S R V W O)
  | [], _, _ => []
  | (fuel, input, extra) :: requests, parser, world =>
    let report := runPush machine hooks capacity fuel input extra parser world
    report :: runPushes machine hooks capacity requests report.state report.world

structure TokenCall (S T A : Type) where
  major : S
  minor : T
  extra : A

def TokenCall.input (token : TokenCall S T A) : Input S T :=
  .token token.major token.minor

def completeRequests (fuel : Nat) (eof : T) (eofExtra : A) :
    List (TokenCall S T A) → List (Nat × Input S T × A)
  | [] => [(fuel, .eof eof, eofExtra)]
  | token :: tokens => (fuel, token.input, token.extra) :: completeRequests fuel eof eofExtra tokens

/-- The exact reports of the calls made, and the final state with the
concatenated events and the halt of the complete stream. -/
structure CompleteReport (C A K S R V W O : Type) where
  calls : List (PushReport C A K S R V W O)
  summary : PushReport C A K S R V W O
  deriving DecidableEq

def CompleteReport.eof (report : PushReport C A K S R V W O) :
    CompleteReport C A K S R V W O :=
  ⟨[report], report⟩

/-- An accept while processing an ordinary token invalidates the complete
stream. The raw call report is retained. -/
def CompleteReport.stop (report : PushReport C A K S R V W O) :
    CompleteReport C A K S R V W O :=
  ⟨[report], if report.halt = .accepted then { report with halt := .invalid } else report⟩

def CompleteReport.shift (head : PushReport C A K S R V W O)
    (tail : CompleteReport C A K S R V W O) : CompleteReport C A K S R V W O :=
  ⟨head :: tail.calls, { tail.summary with events := head.events ++ tail.summary.events }⟩

/-- Advance only after a shift of an ordinary token. The first other halt
ends the stream, retaining that call's effects, including on exhaustion.
After all tokens shift, make exactly one explicit EOF call. -/
def runComplete (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) :
    List (TokenCall S T A) → Parser C A K S V → W → CompleteReport C A K S R V W O
  | [], parser, world => .eof (runPush machine hooks capacity fuel (.eof eof) eofExtra parser world)
  | token :: tokens, parser, world =>
    let head := runPush machine hooks capacity fuel token.input token.extra parser world
    if head.halt = .shifted then
      .shift head (runComplete machine hooks capacity fuel eof eofExtra tokens head.state head.world)
    else .stop head

end Silmaril.Formats.Lemon.Runtime
