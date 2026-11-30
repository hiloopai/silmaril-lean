module
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.GrammarSource.Defs
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Emitted.GrammarSource

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted

open Silmaril.Formats.Lemon.Semantics

/-- Each pinned profile's actual replay input has a checked lineage from
the embedded grammar source through ordered actions and normalization. -/
public theorem Profile.replay_lineage (profile : Profile) :
    ReplayLineage profile profile.replayInput :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Emitted.replay_lineage profile

/-- Clean acceptance at explicit EOF by the decoded source loop is equivalent
to a derivation under the policy of the independently checked normalized
input. Capacity is positive and fixed, fuel bounds each call, and the trace
and the original token yield are exact. -/
public theorem Profile.source_accepted_iff_grammar_derivation {T : Type} (profile : Profile)
    {capacity : Nat} (positive : 0 < capacity) (fuel : Nat)
    (tokens : List (Token T)) (eof : T) (trace : Trace T) :
    (match profile.source.pushTable profile.normalized.logicalStateCount profile.grammar with
      | none => False
      | some table => SourceAccepted table capacity fuel tokens eof trace) ↔
      GrammarDerivation profile capacity fuel tokens eof trace :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Emitted.source_accepted_iff_grammar_derivation
    profile profile.replay_lineage positive fuel tokens eof trace

end Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted
