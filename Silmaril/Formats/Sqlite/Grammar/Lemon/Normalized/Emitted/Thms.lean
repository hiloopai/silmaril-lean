module
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Emitted.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.Thms
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Emitted.Default
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Emitted.Extended

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted

open Silmaril.Formats.Lemon.Semantics

/-- The emitted normalized snapshot and the sparse grammar certificate use
exactly the same total runtime queries for either pinned profile. -/
public theorem Profile.replay_queries_eq (profile : Profile) :
    (profile.normalized.tables.forPush profile.grammar).queries = profile.replayQueries := by
  cases profile
  · exact Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Emitted.Default.queries_eq
  · exact Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Emitted.Extended.queries_eq

/-- Each emitted profile carries a checked normalized grammar policy. -/
public theorem Profile.replay_checked (profile : Profile) : profile.replayPolicy.check = true := by
  cases profile
  · exact Normalized.default_checked
  · exact Normalized.extended_checked

/-- The emitted snapshot supplies all local runtime agreement facts for its policy. -/
public theorem Profile.replay_agreement (profile : Profile) :
    Agreement (profile.normalized.tables.forPush profile.grammar) profile.replayPolicy := by
  change QueryAgreement (profile.normalized.tables.forPush profile.grammar).queries profile.replayPolicy
  rw [profile.replay_queries_eq]
  cases profile
  · exact Normalized.default_agreement
  · exact Normalized.extended_agreement

/-- The machine in the source-loop theorems uses the sparse certified queries. -/
public theorem Profile.replay_machine_eq {T V : Type} (profile : Profile) (shiftValue : T → V) :
    ((profile.normalized.tables.forPush profile.grammar).machine shiftValue) =
      profile.replayQueries.machine shiftValue :=
  congrArg (fun queries => queries.machine shiftValue) profile.replay_queries_eq

/-- This also aligns occurrence metadata and callback values, including the
raw lookahead, with the syntax hooks of the grammar certificate. -/
public theorem Profile.replay_syntaxHooks_eq {T : Type} (profile : Profile) :
    syntaxHooks (T := T) (profile.normalized.tables.forPush profile.grammar) =
      syntaxHooksWith profile.replayQueries :=
  congrArg (syntaxHooksWith (T := T)) profile.replay_queries_eq

/-- The machine obtained from the emitted C data can be used directly in
source-loop results stated with the sparse certified runtime. -/
public theorem Profile.source_replay_machine_eq {T V : Type} (profile : Profile)
    (shiftValue : T → V) :
    (profile.source.pushTable profile.normalized.logicalStateCount profile.grammar).map
      (fun table => table.machine shiftValue) =
      some (profile.replayQueries.machine shiftValue) := by
  rw [profile.machine_eq, profile.replay_machine_eq]

/-- All syntax reports agree, including early rejection, overflow,
exhaustion and replay from a nonempty initial stack. -/
public theorem Profile.replay_run_eq {T : Type} (profile : Profile) (capacity fuel : Nat)
    (eof : T) (tokens : List (Token T)) (stack : RuntimeStack T) :
    run (profile.normalized.tables.forPush profile.grammar) capacity fuel eof tokens stack =
      runWith profile.replayQueries capacity fuel eof tokens stack :=
  congrArg (fun queries => runWith queries capacity fuel eof tokens stack) profile.replay_queries_eq

/-- The emitted snapshot has the checked grammar's exact acceptance and
abstract callback observations for complete streams. -/
public theorem Profile.replay_accepted_iff {T : Type} (profile : Profile) {capacity : Nat}
    (positive : 0 < capacity) (fuel : Nat) (tokens : List (Token T)) (eof : T) (trace : Trace T) :
    run (profile.normalized.tables.forPush profile.grammar) capacity fuel eof tokens [] =
      ⟨.accepted, [], (), trace⟩ ↔
      ∃ root bound, bound ≤ fuel ∧ Stream profile.replayPolicy capacity eof tokens [] root trace bound ∧
        root.tree.yield = tokens := by
  rw [profile.replay_run_eq]
  cases profile
  · exact Normalized.default_accepted_iff positive fuel tokens eof trace
  · exact Normalized.extended_accepted_iff positive fuel tokens eof trace

end Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted
