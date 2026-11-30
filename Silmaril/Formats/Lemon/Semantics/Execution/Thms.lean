module
public import Silmaril.Formats.Lemon.Semantics.Execution.Agreement.Thms
public import Silmaril.Formats.Lemon.Semantics.Thms
import Silmaril.Proofs.Formats.Lemon.GrammarDerivation

namespace Silmaril.Formats.Lemon.Semantics

open Table.Runtime (PushTable PushControl PushQueries)

variable {T : Type} {table : PushTable} {policy : Policy PushControl} {capacity : Nat}

/-- Every finite derivation realizes the exact parser state and syntax trace once
fuel covers all its decisions, including the returning decision. -/
public theorem Derives.push_eq (agreement : Agreement table policy) {look : Look T}
    {stack : Stack T} {out : Outcome PushControl T} {trace : Trace T} {n : Nat}
    (d : Derives policy capacity look stack out trace n) (fuel : Nat) (enough : n ≤ fuel) :
    push table capacity fuel look (stack.map Frame.entry) = out.report trace :=
  Proofs.Formats.Lemon.GrammarDerivation.derives_push agreement d fuel enough

/-- A successful push from a labeled path has a derivation fitting its fuel.
The capacity includes the sentinel. Overflow and exhaustion are separate returns. -/
public theorem push_derives (agreement : Agreement table policy) (checked : policy.check = true)
    {look : Look T} {stack : Stack T} (path : Path policy stack) (fits : stack.length + 1 ≤ capacity)
    {fuel : Nat} (success : (push table capacity fuel look (stack.map Frame.entry)).halt = look.success) :
    ∃ out trace n, n ≤ fuel ∧ Derives policy capacity look stack out trace n ∧
      push table capacity fuel look (stack.map Frame.entry) = out.report trace :=
  Proofs.Formats.Lemon.GrammarDerivation.push_derives agreement (Policy.local_of_check checked) path fits success

/-- Exact acceptance and syntax trace for complete streams from the empty
stack. The derivation bounds the decisions needed per push. -/
public theorem run_accepted_iff (agreement : Agreement table policy) (checked : policy.check = true)
    (capacityPositive : 0 < capacity) (fuel : Nat) (tokens : List (Token T))
    (eof : T) (trace : Trace T) :
    run table capacity fuel eof tokens [] = ⟨.accepted, [], (), trace⟩ ↔
      ∃ root bound, bound ≤ fuel ∧ Stream policy capacity eof tokens [] root trace bound ∧
        root.tree.yield = tokens :=
  Proofs.Formats.Lemon.GrammarDerivation.run_accepted_iff agreement
    (Policy.local_of_check checked) capacityPositive fuel tokens eof trace

/-- The complete-stream theorem with finite checks for both premises. -/
public theorem run_accepted_iff_of_checks (agreement : Agreement.check table policy = true)
    (checked : policy.check = true) (capacityPositive : 0 < capacity)
    (fuel : Nat) (tokens : List (Token T)) (eof : T) (trace : Trace T) :
    run table capacity fuel eof tokens [] = ⟨.accepted, [], (), trace⟩ ↔
      ∃ root bound, bound ≤ fuel ∧ Stream policy capacity eof tokens [] root trace bound ∧
        root.tree.yield = tokens :=
  run_accepted_iff (Agreement.of_check agreement) checked capacityPositive fuel tokens eof trace

/-- The same accepted-stream and callback observation theorem at the query boundary. -/
public theorem run_with_accepted_iff {queries : PushQueries}
    (agreement : QueryAgreement queries policy) (checked : policy.check = true)
    (capacityPositive : 0 < capacity) (fuel : Nat) (tokens : List (Token T))
    (eof : T) (trace : Trace T) :
    runWith queries capacity fuel eof tokens [] = ⟨.accepted, [], (), trace⟩ ↔
      ∃ root bound, bound ≤ fuel ∧ Stream policy capacity eof tokens [] root trace bound ∧
        root.tree.yield = tokens :=
  Proofs.Formats.Lemon.GrammarDerivation.run_accepted_iff agreement
    (Policy.local_of_check checked) capacityPositive fuel tokens eof trace

end Silmaril.Formats.Lemon.Semantics
