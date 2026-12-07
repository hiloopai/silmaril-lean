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
`extension_of_checks` requires that separate finite computation. The stronger
`templates_of_source` discharges it from `OrdinaryChecks`, a successful
source build, active RF-selector agreement, and syntactic coverage and leaf
shapes. The build enforces the empty active SC/fence cut and interprets the
classifier as Load or Store, never RMW. `holds_of_source` then attaches this
result to the installed queue using the separately checked AST/index match.
No root truth is a premise of the stronger theorem. The algebra rejects
wrong result sorts for Boolean operators, constants, and strict comparisons;
constructors must belong to Event or EventType as appropriate. Equality also
rejects mixed argument sorts. The typed matcher separately checks the full
DAG signatures and pins the intended operator names and Event endpoints.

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

The first unproved installed definitions after the ordinary verdict roots
are `race` and `conflict` (GenericModel slots 414–485); a defining equation
for `race` is distinct from an ordinary admission check or a UB verdict.
The first missing dependency definition for the PSC cone is `scb` (594–629),
followed by `sb_neq_loc` (630–665), `hbf` (666–701) and `fhb` (702–737).
The release-sequence gap is `rs`, `rs_prime`, `rfstar` (954–1061). These
ranges follow from the pinned loader's reverse binding order and
GenericModel's candidate/complement grids of 36 rows, bracketed by the
adjacent captured families; they are a source audit, not a checked capture
of those roots. The separate export occupies 1098–1133. Even for the
HB/ECO operand definitions already captured in the forward direction, this
reverse theorem does not yet assert satisfaction of their own equations.
Completing the full query would require those auxiliary equations and the
non-CAT batches, not just more source verdicts.
