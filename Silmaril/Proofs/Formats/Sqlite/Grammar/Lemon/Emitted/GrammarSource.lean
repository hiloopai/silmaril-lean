module
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.GrammarSource.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted.SourceLoop.Acceptance.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Thms

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Emitted

open Silmaril.Formats.Lemon.Semantics
open Silmaril.Formats.Sqlite.Grammar.Lemon
open Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted

public theorem replay_lineage (profile : Profile) : ReplayLineage profile profile.replayInput := by
  cases profile
  · exact {
      grammar := Pinned.default_source
      lr0 := Pinned.Construction.default_lr0
      first := Pinned.First.default_first
      lookahead := Pinned.Lookahead.default_lookahead
      actions := Pinned.Actions.default_actions
      symbols := Normalized.Logical.default_symbols_eq
      normalization := ⟨Normalized.Logical.Default.order, Normalized.Logical.Default.resort,
        Normalized.Logical.default_numbering, Normalized.Logical.default_discovery,
        Normalized.Logical.default_resort, Normalized.Logical.default_retained,
        Normalized.Logical.default_image⟩
      input_eq := rfl }
  · exact {
      grammar := Pinned.extended_source
      lr0 := Pinned.Construction.extended_lr0
      first := Pinned.First.extended_first
      lookahead := Pinned.Lookahead.extended_lookahead
      actions := Pinned.Actions.extended_actions
      symbols := Normalized.Logical.extended_symbols_eq
      normalization := ⟨Normalized.Logical.Extended.order, Normalized.Logical.Extended.resort,
        Normalized.Logical.extended_numbering, Normalized.Logical.extended_discovery,
        Normalized.Logical.extended_resort, Normalized.Logical.extended_retained,
        Normalized.Logical.extended_image⟩
      input_eq := rfl }

public theorem source_accepted_iff_grammar_derivation {T : Type} (profile : Profile)
    (lineage : ReplayLineage profile profile.replayInput) {capacity : Nat} (positive : 0 < capacity)
    (fuel : Nat) (tokens : List (Token T)) (eof : T) (trace : Trace T) :
    (match profile.source.pushTable profile.normalized.logicalStateCount profile.grammar with
      | none => False
      | some table => SourceAccepted table capacity fuel tokens eof trace) ↔
      GrammarDerivation profile capacity fuel tokens eof trace := by
  have policyEq : profile.replayInput.policy profile.grammar = profile.replayPolicy := by
    cases profile <;> rfl
  constructor
  · intro accepted
    refine ⟨profile.replayInput, lineage, ?_⟩
    rw [policyEq]
    exact (profile.source_stream_accepted_iff positive fuel tokens eof trace).mp accepted
  · rintro ⟨input, certified, derived⟩
    rw [certified.input_eq, policyEq] at derived
    exact (profile.source_stream_accepted_iff positive fuel tokens eof trace).mpr derived

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Emitted
