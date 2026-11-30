module
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Defs
public import Silmaril.Formats.Lemon.Semantics.Execution.Thms
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Default
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Extended

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized

open Silmaril.Formats.Lemon.Semantics

/-- Every local grammar obligation holds for the admitted default commitments. -/
public theorem default_checked : defaultPolicy.check = true :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.default_checked

/-- Every local grammar obligation holds for the admitted extended commitments. -/
public theorem extended_checked : extendedPolicy.check = true :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.extended_checked

/-- The normalized default push queries agree with the checked default policy. -/
public theorem default_agreement : QueryAgreement defaultQueries defaultPolicy :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.default_agreement

/-- The normalized extended push queries agree with the checked extended policy. -/
public theorem extended_agreement : QueryAgreement extendedQueries extendedPolicy :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.extended_agreement

/-- Exact accepted-stream, source-tree and callback observations for the
admitted normalized default boundary, with the original token yield. -/
public theorem default_accepted_iff {T : Type} {capacity : Nat} (positive : 0 < capacity)
    (fuel : Nat) (tokens : List (Token T)) (eof : T) (trace : Trace T) :
    runWith defaultQueries capacity fuel eof tokens [] = ⟨.accepted, [], (), trace⟩ ↔
      ∃ root bound, bound ≤ fuel ∧ Stream defaultPolicy capacity eof tokens [] root trace bound ∧
        root.tree.yield = tokens :=
  run_with_accepted_iff default_agreement default_checked positive fuel tokens eof trace

/-- Exact accepted-stream, source-tree and callback observations for the
admitted normalized extended boundary, with the original token yield. -/
public theorem extended_accepted_iff {T : Type} {capacity : Nat} (positive : 0 < capacity)
    (fuel : Nat) (tokens : List (Token T)) (eof : T) (trace : Trace T) :
    runWith extendedQueries capacity fuel eof tokens [] = ⟨.accepted, [], (), trace⟩ ↔
      ∃ root bound, bound ≤ fuel ∧ Stream extendedPolicy capacity eof tokens [] root trace bound ∧
        root.tree.yield = tokens :=
  run_with_accepted_iff extended_agreement extended_checked positive fuel tokens eof trace

end Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized
