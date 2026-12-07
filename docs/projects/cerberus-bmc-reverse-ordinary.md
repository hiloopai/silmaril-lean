# Reverse interpretation of the installed ordinary RC11 fragment

`Admission.OrdinaryVerdicts.Reverse` checks an extension in the opposite
direction from `local_ordinary_of_check`. The input to `build` is the
independent source candidate, the Event equivalence, and that candidate's RF
inverse. It has no queue, admission table, model, or readout input. It gives the
installed CAT symbols interpretations from actual source named bindings and
source primitives. In particular the `sb_rf` clocks count predecessors in the
positive closure of the *source* `sb | rf` matrix. `rank_of_build` proves
strict increase on its live edges given source acyclicity: for an edge `a→b`,
all predecessors of `a` are predecessors of `b`, and `a` belongs only to the
latter set. The builder requires empty active SC and fence classifications.
`psc_of_build` proves the source's guarded PSC empty; the scoped interpretation
sets all installed PSC helper cells to false and gives the unused SC clock a
total value. These are new choices, not the forward receipt's values.

`indexed` separately checks the actual rooted CAT shapes and complete unique
coverage in the enumerator's installed memory index. `proveTemplates` folds
the matched typed expression trees, including their actual DAG references,
under this source algebra. It needs no solver invocation, status, secondary
model, model completion or sidecar readouts. `holds_of_checks` transfers the
composed values to the actual term references via `evalMatchedWith`;
`extension_of_checks` packages the resulting source-driven interpretation.
The checked finite cut comprises all 90 verdict roots and 108 PSC equations.
The theorem requires the separate finite computation: it is not a general
completeness implication from source verdicts to an arbitrary supplied queue.

Regression: the pinned candidate's extension satisfies the 198 templates.
Changing its supplied RF inverse for Event 2 from Event 1 to future Event 3
leaves the source rank in place but breaks the installed `sb | rf` operand
bridge and is rejected. The check does not substitute an observed selector or
clock when matching fails.

## Boundary

`CatSmt.script_sat_iff`, `CatSmt.Staged.extend_binding`/`extend_check`,
`GuardedSmt.eval_iff_transGen`, and `WitnessSmt.script_sat_iff` justify the
library's *own* guarded SMT encodings. They do not identify their equations
with GenericModel's installed queue. In particular GenericModel uses integer
order implications for acyclicity rather than the staged library's closure
diagonal. This reverse checker establishes the attached fragment via typed
syntax and the source algebra instead.

The fragment does **not** include Common guard, type, memory-order, scalar
RF/value, location, allocation, or coherence-clock constraints (even where the
interpretation gives some of those symbols a value). It does not check the
SSA/binding/assume/return/blocker batches. It assigns named values to
`hb`/`sb`/`eco`/`fr`/`mo` for use in verdicts but does not assert satisfaction
of their defining families here. In particular `scb`, `fhb` and `hbf` are
leaves of the matched `psc_base` trees: their **own installed definitions**
are outside the checked roots, as are `sb_neq_loc`, release-sequence/`rfstar`,
synchronizes-with, and the separate builtin HB export. No `race` or other
flag/UB judgement, full SMT model extension, or capture authenticity follows.
