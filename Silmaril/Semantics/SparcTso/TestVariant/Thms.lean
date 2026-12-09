module

public import Silmaril.Semantics.SparcTso.TestVariant.Defs
public import Silmaril.Semantics.SparcTso.Litmus.Defs
import Silmaril.Proofs.Semantics.SparcTso.TestVariant.Dekker

/-!
# SPARC TSO: the Dekker witness under non-flushing tests

**A variant, not the paper's semantics.** Under the printed clauses the paper's
Dekker failure is impossible (`dekker_program_no_violation`), because a relational
test flushes the buffer. Under the variant `Cmd.ptsoNF` of
`Silmaril.Semantics.SparcTso.TestVariant.Defs`, whose relational tests read under
the buffer, the paper's witness exists. Each thread has the TSO pomset
`δ → ā:=1 → b=0 → δ → a:=1 → δ → c̄:=1 → c:=1`, the paper's second Dekker family
padded with `δ`, and the program executes from all zeros to `z = w = 1`.

This shows that the paper's Dekker discussion matches a non-flushing test clause.
It does not claim that this clause is the authors' intended repair.

Proofs are in `Silmaril.Proofs.Semantics.SparcTso.TestVariant`.
-/

public section

namespace Silmaril.Semantics.SparcTso.ExecutionExamples

/-- Under non-flushing tests, the Dekker program executes from the all-zero state
(empty buffers) to the state with every location `1`, so mutual exclusion fails. -/
theorem dekker_variant_violation : (allAt 0, allAt 1) ∈ dekker.execNF :=
  Proofs.Semantics.SparcTso.TestVariant.dekker_violation

theorem dekker_variant_violation' :
    ∃ σ', (allAt 0, σ') ∈ dekker.execNF ∧ σ' (.glob .z) = some 1 ∧ σ' (.glob .w) = some 1 :=
  ⟨_, dekker_variant_violation, rfl, rfl⟩

end Silmaril.Semantics.SparcTso.ExecutionExamples
