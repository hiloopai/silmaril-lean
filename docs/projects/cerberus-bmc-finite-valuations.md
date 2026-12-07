# Finite valuation union of Preexec witness scripts

[`FiniteValuations.script`](../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Defs.lean) builds one `Logic.Smt.Script` for a supplied `Preexecution σ`, its concrete metadata and a finite `List σ`. It shares the canonical integer RF-selector and coherence-clock declarations and the selector range assertions. A single disjunction then chooses among the **complete** conjunctions of witness and pinned ordinary RC11 checks built at each valuation. It cannot mix checks from different valuations. An empty list is unsatisfiable; duplicates are harmless.

The [public theorems](../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Thms.lean) prove that a model holds iff it holds a single-valuation script in the list, using the same RF/clock values. Satisfiability is therefore equivalent to existence of both a listed valuation and a finite witness passing its base and ordinary CAT checks. With the Preexec metadata partition check, this is also equivalent to existence of a consistent `ConcreteRC11.run` report, with or without UB. The range conditions allow a common model to be decoded for every branch and prove that all branch terms evaluate to Booleans, even when a branch fails a check; the SMT evaluator does not short-circuit failed evaluations.

The regression uses a pre-lowered guarded read and no writers, and checks that [the finite Core body composer (#7898)](https://github.com/hiloopai/silmaril-lean/pull/7898) produces the supplied `Preexecution Bool`. The active-only domain is unsatisfiable; a model for the inactive valuation satisfies the union containing both valuations. The inactive read still has a bounded selector and a positive clock.

For a pre-execution already parameterized by `Fin k → Bool`, [`Logic.boolDomain`](../../Silmaril/Logic/BoolDomain/Thms.lean) enumerates all Boolean assignments, including the single empty assignment at `k = 0`. `FiniteValuations.sat_boolDomain_iff` removes the list-membership premise for this domain: the script is satisfiable exactly when some Boolean valuation and finite RF/clock witness pass the same base and pinned ordinary RC11 checks. A two-bit regression with a guarded read and no writer rules out both equal-bit assignments and shows satisfiability over the full domain.

The compiler takes `Preexecution σ` at the existing interface, with supplied metadata. It neither imports nor changes the Core composer; only the integration regression imports it. Boolean coverage does not select a carrier from Core or SSA, establish source realizability, or imply parity with an installed enumerator or solver. The valuation choice is a semantic branch, not an additional variable in the model. Term size accumulates across valuations; this does not share CAT stages.

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Tests \
  +Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Audits \
  +Silmaril.Cerberus.Bmc.PreexecSmt.Tests +Silmaril.Cerberus.Bmc.WitnessSmt.Tests \
  +Silmaril.Cerberus.Bmc.WitnessSmt.Audits +tests.cerberus.BmcCorePreexec
```
