module

public import Silmaril.Machine.Lemon.Pipeline.Defs
public import Silmaril.Formats.Lemon.Runtime.TokenSource.Thms
public import Silmaril.Formats.Lemon.Runtime.Actions.Defs
import Silmaril.Semantics.Tokens.Driver.Thms

namespace Silmaril.Machine.Lemon.Pipeline.Proofs

open Silmaril.Tokens.Driver
open Silmaril.Formats.Lemon.Runtime
open Silmaril.Semantics.FunctionBag

variable {α L Tok E C Context Extra K S Rule Minor Value World O SO Receipt : Type}
variable {model : Model α L Tok E Unit Unit C
  (Parser Context Extra K S Value × World) SO (Silmaril.Formats.Lemon.Runtime.Event S Rule O)}
variable {runner : BagRunner C Tok E Unit Unit SO (Silmaril.Formats.Lemon.Runtime.Event S Rule O) Receipt}
variable {machine : Machine K S Rule Minor Value}
variable {actions : Actions.Contract Context Extra K S Rule Minor Value World O}
variable {capacity fuel : Nat} {tokenCall : Located Tok → TokenCall S Minor Extra}
variable {eof : Minor} {eofExtra : Extra}

public theorem acceptedLemon (client : model.Client runner)
    (spec : model.parse = TokenSource.push machine (Actions.handler actions.allows) capacity fuel
      tokenCall eof eofExtra)
    {before after trace l p} (source : model.source l before) (parser : model.parser p before)
    (ready : model.port.ready before) (run : Runs runner.next runner.push before trace .accepted after) :
    ∃ l' p' tokens report, model.lexer.Lexes model.input l tokens l' ∧
      SourceLoop.Sequence machine (Actions.handler actions.allows) capacity fuel eof eofExtra
        (tokens.map tokenCall) p.1 p.2 report ∧
      report.summary.halt = .accepted ∧ report.summary.state = p'.1 ∧ report.summary.world = p'.2 ∧
      report.calls.map (·.events) = (trace.filterMap fun
        | .push _ _ events => some events
        | .pull .. => none) ∧
      model.source l' after ∧ model.parser p' after ∧ model.port.ready after := by
  obtain ⟨l', p', _, refined, finalSource, finalParser, finalReady⟩ :=
    client.returns source parser ready run
  obtain ⟨tokens, lexes, accepts⟩ := refined.accepted
  rw [spec] at accepts
  obtain ⟨report, sequence, halt, state, world, calls⟩ := TokenSource.acceptedSequence accepts
  refine ⟨l', p', tokens, report, lexes, sequence, halt, state, world, ?_,
    finalSource, finalParser, finalReady⟩
  rw [calls]
  congr 1
  funext event
  cases event <;> rfl

end Silmaril.Machine.Lemon.Pipeline.Proofs
