# Finite valuation union of Preexec witness scripts

[`FiniteValuations.script`](../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Defs.lean) builds one `Logic.Smt.Script` for a supplied `Preexecution σ`, its concrete metadata and a finite `List σ`. It shares the canonical integer RF-selector and coherence-clock declarations and the selector range assertions. A single disjunction then chooses among the **complete** conjunctions of witness and pinned ordinary RC11 checks built at each valuation. It cannot mix checks from different valuations. An empty list is unsatisfiable; duplicates are harmless.

The [public theorems](../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Thms.lean) prove that a model holds iff it holds a single-valuation script in the list, using the same RF/clock values. Satisfiability is therefore equivalent to existence of both a listed valuation and a finite witness passing its base and ordinary CAT checks. With the Preexec metadata partition check, this is also equivalent to existence of a consistent `ConcreteRC11.run` report, with or without UB. The range conditions allow a common model to be decoded for every branch and prove that all branch terms evaluate to Booleans, even when a branch fails a check; the SMT evaluator does not short-circuit failed evaluations.

The regression uses a pre-lowered guarded read and no writers, and checks that [the finite Core body composer (#7898)](https://github.com/hiloopai/silmaril-lean/pull/7898) produces the supplied `Preexecution Bool`. The active-only domain is unsatisfiable; a model for the inactive valuation satisfies the union containing both valuations. The inactive read still has a bounded selector and a positive clock.

For a pre-execution already parameterized by `Fin k → Bool`, [`Logic.boolDomain`](../../Silmaril/Logic/BoolDomain/Thms.lean) enumerates all Boolean assignments, including the single empty assignment at `k = 0`. `FiniteValuations.sat_boolDomain_iff` removes the list-membership premise for this domain: the script is satisfiable exactly when some Boolean valuation and finite RF/clock witness pass the same base and pinned ordinary RC11 checks. A two-bit regression with a guarded read and no writer rules out both equal-bit assignments and shows satisfiability over the full domain.

## Race readout from a union model

The union script declares only the RF-selector and coherence-clock integers. It has **no valuation cells and no guard or race cells**. [`Readout.extract_of_holds`](../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Readout/Thms.lean) composes `holds_iff` with [`DecodedUB.extract_of_holds`](cerberus-bmc-preexec-smt.md). Given a model of the union and the partition check, it obtains some listed valuation `v` whose complete ordinary script the model satisfies. The model's own selector and clock cells then decode to choices with a consistent checked `ConcreteRC11.run` report at `v`. `DecodedUB.readout (m.fixed v) ρ` agrees with the checker environment, and the extracted UB view is the masked race projection of that readout. UB is not a rejection.

This is weaker than extracting the valuation or the race report from declared cells:

- `v` is chosen existentially through `holds_iff`, not decoded from the model.
- Its guard readout is the literal activity of `v`.
- Its race readout evaluates `v`'s compiled `race` terms in the model, so it is recomputed from the decoded witness at the chosen valuation.

The [regression](../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Readout/Tests.lean) gives one model that satisfies both listed valuations of a guarded read, with race view `[(41, 92), (92, 41)]` at one and `[]` at the other. Determining the valuation and report from the model alone would need declared valuation cells constrained per branch, and a theorem that the branch holding is exactly the decoded valuation.

The compiler takes `Preexecution σ` at the existing interface, with supplied metadata. It neither imports nor changes the Core composer; only the integration regression imports it. Boolean coverage does not select a carrier from Core or SSA, establish source realizability, or imply parity with an installed enumerator or solver. The valuation choice is a semantic branch, not an additional variable in the model. Term size accumulates across valuations; this does not share CAT stages.

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Tests \
  +Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Audits \
  +Silmaril.Cerberus.Bmc.PreexecSmt.Tests +Silmaril.Cerberus.Bmc.WitnessSmt.Tests \
  +Silmaril.Cerberus.Bmc.WitnessSmt.Audits +tests.cerberus.BmcCorePreexec
```
