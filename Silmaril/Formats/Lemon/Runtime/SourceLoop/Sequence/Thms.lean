module
public import Silmaril.Formats.Lemon.Runtime.SourceLoop.Sequence.Defs
import Silmaril.Proofs.Formats.Lemon.Runtime.SourceLoop.Sequence

namespace Silmaril.Formats.Lemon.Runtime.SourceLoop

variable {C A K S R T V W O : Type}

/-- Replay agrees with the sequence of source returns, with one bounded
witness for every call made. A sequence ending in exhaustion or another
unsupported call has no such witness. -/
public theorem sequence_iff (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) (tokens : List (TokenCall S T A))
    (parser : Parser C A K S V) (world : W) (report : CompleteReport C A K S R V W O) :
    Sequence machine hooks.handler capacity fuel eof eofExtra tokens parser world report ↔
      runComplete machine hooks capacity fuel eof eofExtra tokens parser world = report ∧
        ∀ call ∈ report.calls, call.halt.returned :=
  Proofs.sequence_iff machine hooks capacity fuel eof eofExtra tokens parser world report

/-- Only the calls actually made contribute reports, even when a token
fails or exhausts the budget before EOF. -/
public theorem calls_eq_prefix (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) (tokens : List (TokenCall S T A))
    (parser : Parser C A K S V) (world : W) :
    let report := runComplete machine hooks capacity fuel eof eofExtra tokens parser world
    report.calls = runPushes machine hooks capacity
      ((completeRequests fuel eof eofExtra tokens).take report.calls.length) parser world :=
  Proofs.calls_eq_prefix machine hooks capacity fuel eof eofExtra tokens parser world

/-- The summary concatenates the exact events of the calls that ran,
including partial effects of the last call on exhaustion. -/
public theorem summary_events (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) (tokens : List (TokenCall S T A))
    (parser : Parser C A K S V) (world : W) :
    let report := runComplete machine hooks capacity fuel eof eofExtra tokens parser world
    report.summary.events = report.calls.flatMap (·.events) :=
  Proofs.summary_events machine hooks capacity fuel eof eofExtra tokens parser world

/-- Acceptance executes every scheduled call and the final EOF call
accepts. Every call has a bounded source return by `sequence_iff`. -/
public theorem accepted_calls (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) (tokens : List (TokenCall S T A))
    (parser : Parser C A K S V) (world : W) :
    let report := runComplete machine hooks capacity fuel eof eofExtra tokens parser world
    report.summary.halt = .accepted →
      report.calls = runPushes machine hooks capacity (completeRequests fuel eof eofExtra tokens) parser world ∧
      report.calls.getLast?.map (·.halt) = some .accepted ∧
      (∀ call ∈ report.calls, call.halt.returned) :=
  Proofs.accepted_calls machine hooks capacity fuel eof eofExtra tokens parser world

/-- Source witnesses for every scheduled call, ending in acceptance at
EOF, replay all requests with the same reports and concatenated events. -/
public theorem accepted_replay (machine : Machine K S R T V) (hooks : Hooks C A K S R T V W O)
    (capacity fuel : Nat) (eof : T) (eofExtra : A) {tokens : List (TokenCall S T A)}
    {parser : Parser C A K S V} {world : W} {report : CompleteReport C A K S R V W O}
    (source : Sequence machine hooks.handler capacity fuel eof eofExtra tokens parser world report)
    (full : report.calls.length = tokens.length + 1)
    (last : report.calls.getLast?.map (·.halt) = some .accepted) :
    let replay := runPushes machine hooks capacity (completeRequests fuel eof eofExtra tokens) parser world
    report.summary.halt = .accepted ∧ report.calls = replay ∧
      report.summary.events = replay.flatMap (·.events) :=
  Proofs.accepted_replay machine hooks capacity fuel eof eofExtra source full last

end Silmaril.Formats.Lemon.Runtime.SourceLoop
