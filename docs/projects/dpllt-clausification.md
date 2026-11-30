# Ground UFLIA clausification

[Skeleton extraction and encoding](../../Silmaril/Logic/Smt/DPLLT/Clausification/Defs.lean)
take a finite list of ground UFLIA Boolean terms and produce an `AtomMap` and
a DIMACS CNF. The traversal lowers Boolean constants, negation, conjunction,
disjunction, Boolean equality and Boolean `ite`. It keeps integer comparisons,
non-Boolean equality and Boolean-valued uninterpreted applications as opaque
theory atoms, with their arguments intact.

The atom table records occurrences by default. A caller can supply an
`AtomTest` backed by a proof that a successful comparison implies term equality.
A miss allocates a new index. The test can decline matches and works without a
decidable equality instance on the whole UFLIA signature.

The encoder uses the pinned Lean toolchain's cached and-inverter graphs and
verified Tseitin encoding. A table entry at index `i` keeps variable `i + 1`.
The gate variables use `atomCount + node + 1`, so their numbering can have
gaps. The CNF includes a unit asserting the output. The optional atom test
scans existing entries for each opaque occurrence. The walk traverses Boolean
occurrences, so shared source syntax can be revisited. The extension evaluates
a node on demand, and evaluating several nodes can revisit their shared inputs.

## Semantics and solver boundary

[The public theorems](../../Silmaril/Logic/Smt/DPLLT/Clausification/Thms.lean)
show that any UFLIA model satisfying the input gives a satisfying Boolean
assignment. The extension keeps the model's atom values and evaluates the
auxiliary nodes under those values. Conversely, a CNF assignment and a UFLIA
model realizing its atom values certify that the same model satisfies the
source. A Boolean assignment alone can satisfy the CNF for a theory-inconsistent
input.

A solver can use `Skeleton.projectTrail` to obtain signed theory assumptions
from a Boolean trail and retain the full trail for Boolean propagation.
The existing `ValidClause` interface licenses learned clauses over the
theory indices. `unsat_of_learned_unsat` transports a Boolean refutation after
adding those clauses to the source. A pure Boolean refutation can also go
through `unsatReduction` and an existing `SoundChecker`.
The [ground calculus](https://github.com/hiloopai/silmaril-lean/pull/5728)
takes a `Problem atoms` whose literals are all theory atoms. Running its rules
over a mixed Boolean trail will require a solver adapter.

[Checked examples](../../Silmaril/Logic/Smt/DPLLT/Clausification/Tests.lean)
prove the SMT model extension and show how accepted LRAT certificates lift to
the source. Executable guards pin the DIMACS body, the projected trail and atom
sharing, and run the LRAT checker both with and without a learned arithmetic clause.

The Boolean reduction uses Tseitin's definitional encoding.
G. S. Tseitin, *On the Complexity of Derivation in Propositional Calculus*,
in *Automation of Reasoning*, 1983 English reprint.
[DOI](https://doi.org/10.1007/978-3-642-81955-1_28)
