# Finite valuation union of Preexec witness scripts

[`FiniteValuations.script`](../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Defs.lean) builds one `Logic.Smt.Script` for a supplied `Preexecution σ`, its concrete metadata and a finite `List σ`. It shares the canonical integer RF-selector and coherence-clock declarations and the selector range assertions. A single disjunction then chooses among the **complete** conjunctions of witness and pinned ordinary RC11 checks built at each valuation. It cannot mix checks from different valuations. An empty list is unsatisfiable; duplicates are harmless.

The [public theorems](../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Thms.lean) prove that a model holds iff it holds a single-valuation script in the list, using the same RF/clock values. Satisfiability is therefore equivalent to existence of both a listed valuation and a finite witness passing its base and ordinary CAT checks. With the Preexec metadata partition check, this is also equivalent to existence of a consistent `ConcreteRC11.run` report, with or without UB. The range conditions allow a common model to be decoded for every branch and prove that all branch terms evaluate to Booleans, even when a branch fails a check; the SMT evaluator does not short-circuit failed evaluations.

The regression uses a pre-lowered guarded read and no writers, and checks that [the finite Core body composer (#7898)](https://github.com/hiloopai/silmaril-lean/pull/7898) produces the supplied `Preexecution Bool`. The active-only domain is unsatisfiable; a model for the inactive valuation satisfies the union containing both valuations. The inactive read still has a bounded selector and a positive clock.

The valuation compiler takes `Preexecution σ` at the existing interface, given metadata and a finite valuation list. It neither imports nor changes the Core composer; only the integration regression imports it. Neither source guard or SSA lowering nor valuation enumeration is implemented. The valuation choice is a semantic branch, not an additional variable in the model. Term size accumulates across valuations; this does not share CAT stages or claim external solver or source-execution equivalence.

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Tests \
  +Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Audits \
  +Silmaril.Cerberus.Bmc.PreexecSmt.Tests +Silmaril.Cerberus.Bmc.WitnessSmt.Tests \
  +Silmaril.Cerberus.Bmc.WitnessSmt.Audits +tests.cerberus.BmcCorePreexec
```
