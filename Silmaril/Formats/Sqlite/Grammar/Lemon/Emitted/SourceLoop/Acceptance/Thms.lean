module
public import Silmaril.Formats.Lemon.Semantics.Execution.SourceLoop.Acceptance.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Emitted.Thms
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Emitted.SourceAcceptance

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted

open Silmaril.Formats.Lemon.Semantics

/-- For either public profile, a bounded, clean acceptance of the
decoded emitted source loop is exactly a checked grammar derivation
with the original token yield and the same ordered syntax observations. -/
public theorem Profile.source_stream_accepted_iff {T : Type} (profile : Profile) {capacity : Nat}
    (positive : 0 < capacity) (fuel : Nat) (tokens : List (Token T)) (eof : T) (trace : Trace T) :
    (match profile.source.pushTable profile.normalized.logicalStateCount profile.grammar with
      | none => False
      | some table => SourceAccepted table capacity fuel tokens eof trace) ↔
      ∃ root bound, bound ≤ fuel ∧ Stream profile.replayPolicy capacity eof tokens [] root trace bound ∧
        root.tree.yield = tokens := by
  rw [profile.pushTable_eq]
  exact sourceAccepted_iff_of_queries (Proofs.Formats.Sqlite.Grammar.Lemon.Emitted.source_query_bridge profile)
    profile.replay_agreement profile.replay_checked positive fuel tokens eof trace

end Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted
