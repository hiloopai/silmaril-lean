module

public import Silmaril.Formats.Lemon.Runtime.TokenSource.Defs
import Silmaril.Proofs.Formats.Lemon.Runtime.TokenSource.Sequence

namespace Silmaril.Formats.Lemon.Runtime.TokenSource

open Silmaril.Tokens.Driver (Located Accepts)

variable {C A K S R T V W O Tok : Type}
variable {machine : Machine K S R T V} {handler : Handler C A K S R T V W O}
variable {capacity fuel : Nat} {tokenCall : Located Tok → TokenCall S T A} {eof : T} {eofExtra : A}

/-- Successful driver pushes give the existing Lemon sequence, retaining the
accepting parser state, world and exact event batches. -/
public theorem acceptedSequence {before tokens after trace}
    (h : Accepts (push machine handler capacity fuel tokenCall eof eofExtra) before tokens after trace) :
    ∃ report, SourceLoop.Sequence machine handler capacity fuel eof eofExtra
      (tokens.map tokenCall) before.1 before.2 report ∧ report.summary.halt = .accepted ∧
      report.summary.state = after.1 ∧ report.summary.world = after.2 ∧
      report.calls.map (·.events) = trace :=
  Proofs.sequence h

/-- Replay a completed functional push through the same bounded source witness. -/
public theorem push_of_runPush (hooks : Hooks C A K S R T V W O)
    (input : Option (Located Tok)) (before : Parser C A K S V × W) {reply}
    (classifies : let args := encode tokenCall eof eofExtra input
      pushResult (runPush machine hooks capacity fuel args.1 args.2 before.1 before.2).halt = some reply) :
    let args := encode tokenCall eof eofExtra input
    let report := runPush machine hooks capacity fuel args.1 args.2 before.1 before.2
    push machine hooks.handler capacity fuel tokenCall eof eofExtra
      input before reply (report.state, report.world) report.events :=
  Proofs.pushOfRunPush hooks input before classifies

end Silmaril.Formats.Lemon.Runtime.TokenSource
