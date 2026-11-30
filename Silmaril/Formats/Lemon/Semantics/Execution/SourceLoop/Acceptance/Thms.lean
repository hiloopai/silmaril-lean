module
public import Silmaril.Formats.Lemon.Semantics.Execution.SourceLoop.Acceptance.Defs
public import Silmaril.Formats.Lemon.Semantics.Execution.Thms
import Silmaril.Proofs.Formats.Lemon.SourceLoop.Acceptance

namespace Silmaril.Formats.Lemon.Semantics

open Table.Runtime (PushControl PushQueries PushTable)

/-- Source-loop acceptance has exactly the syntax report of the grammar
runner, including the complete trace. -/
public theorem sourceAccepted_iff_run {T : Type} (table : PushTable) {capacity : Nat}
    (positive : 0 < capacity) (fuel : Nat) (tokens : List (Token T)) (eof : T) (trace : Trace T) :
    SourceAccepted table capacity fuel tokens eof trace ↔
      run table capacity fuel eof tokens [] = ⟨.accepted, [], (), trace⟩ :=
  Proofs.Formats.Lemon.SourceLoop.sourceAccepted_iff_run table positive fuel tokens eof trace

public theorem not_sourceAccepted_of_exhaustion {T : Type} (table : PushTable) {capacity : Nat}
    (positive : 0 < capacity) (fuel : Nat) (tokens : List (Token T)) (eof : T) (trace : Trace T)
    (exhausted : (run table capacity fuel eof tokens []).halt = .exhausted) :
    ¬ SourceAccepted table capacity fuel tokens eof trace := by
  intro accepted
  rw [(sourceAccepted_iff_run table positive fuel tokens eof trace).mp accepted] at exhausted
  cases exhausted

/-- A clean source-loop acceptance is equivalent to a bounded grammar
derivation with the original token yield and exact callback observations. -/
public theorem sourceAccepted_iff {T : Type} {table : PushTable} {policy : Policy PushControl}
    {capacity : Nat} (agreement : Agreement table policy) (checked : policy.check = true)
    (positive : 0 < capacity) (fuel : Nat) (tokens : List (Token T)) (eof : T) (trace : Trace T) :
    SourceAccepted table capacity fuel tokens eof trace ↔
      ∃ root bound, bound ≤ fuel ∧ Stream policy capacity eof tokens [] root trace bound ∧
        root.tree.yield = tokens :=
  (sourceAccepted_iff_run table positive fuel tokens eof trace).trans
    (run_accepted_iff agreement checked positive fuel tokens eof trace)

/-- Use a reference query certificate's local agreement facts together
with a local bridge to the source table. The reference can be a sparse
query interface. -/
public theorem sourceAccepted_iff_of_queries {T : Type} {source : PushTable} {reference : PushQueries}
    {policy : Policy PushControl} {capacity : Nat} (bridge : QueryBridge source.queries reference policy)
    (certified : QueryAgreement reference policy)
    (checked : policy.check = true) (positive : 0 < capacity)
    (fuel : Nat) (tokens : List (Token T)) (eof : T) (trace : Trace T) :
    SourceAccepted source capacity fuel tokens eof trace ↔
      ∃ root bound, bound ≤ fuel ∧ Stream policy capacity eof tokens [] root trace bound ∧
        root.tree.yield = tokens :=
  sourceAccepted_iff (Proofs.Formats.Lemon.SourceLoop.agreement_of_queries
    bridge certified) checked positive fuel tokens eof trace

end Silmaril.Formats.Lemon.Semantics
