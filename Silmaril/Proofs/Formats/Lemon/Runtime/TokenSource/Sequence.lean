module

public import Silmaril.Formats.Lemon.Runtime.TokenSource.Defs
import Silmaril.Formats.Lemon.Runtime.SourceLoop.Thms

namespace Silmaril.Formats.Lemon.Runtime.TokenSource.Proofs

open Silmaril.Tokens.Driver (Located Accepts)

variable {C A K S R T V W O Tok : Type}
variable {machine : Machine K S R T V} {handler : Handler C A K S R T V W O}
variable {capacity fuel : Nat} {tokenCall : Located Tok → TokenCall S T A} {eof : T} {eofExtra : A}

public theorem sequence {before tokens after trace}
    (h : Accepts (push machine handler capacity fuel tokenCall eof eofExtra) before tokens after trace) :
    ∃ report, SourceLoop.Sequence machine handler capacity fuel eof eofExtra
      (tokens.map tokenCall) before.1 before.2 report ∧ report.summary.halt = .accepted ∧
      report.summary.state = after.1 ∧ report.summary.world = after.2 ∧
      report.calls.map (·.events) = trace := by
  induction h with
  | eof call =>
    obtain ⟨halt, outcome, source⟩ := call
    have accepted : halt = .accepted := by cases halt <;> simp_all [pushResult]
    subst halt
    exact ⟨.eof _, .eof source, rfl, rfl, rfl, rfl⟩
  | token call _ ih =>
    obtain ⟨halt, outcome, source⟩ := call
    have shifted : halt = .shifted := by cases halt <;> simp_all [pushResult]
    subst halt
    obtain ⟨tail, rest, accepted, state, world, events⟩ := ih
    exact ⟨.shift _ tail, .shift source rfl rest, accepted, state, world,
      congrArg (List.cons _) events⟩

public theorem pushOfRunPush (hooks : Hooks C A K S R T V W O)
    (input : Option (Located Tok)) (before : Parser C A K S V × W) {reply}
    (classifies : let args := encode tokenCall eof eofExtra input
      pushResult (runPush machine hooks capacity fuel args.1 args.2 before.1 before.2).halt = some reply) :
    let args := encode tokenCall eof eofExtra input
    let report := runPush machine hooks capacity fuel args.1 args.2 before.1 before.2
    push machine hooks.handler capacity fuel tokenCall eof eofExtra
      input before reply (report.state, report.world) report.events := by
  let args := encode tokenCall eof eofExtra input
  let report := runPush machine hooks capacity fuel args.1 args.2 before.1 before.2
  have returned : report.halt.returned := by
    change pushResult report.halt = some reply at classifies
    cases h : report.halt <;> simp_all [Halt.returned, pushResult]
  exact ⟨report.halt, classifies, (SourceLoop.runPush_iff ..).mpr ⟨rfl, returned⟩⟩

end Silmaril.Formats.Lemon.Runtime.TokenSource.Proofs
