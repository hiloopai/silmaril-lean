# Finite valuation union of Preexec witness scripts

[`FiniteValuations.script`](../../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Defs.lean) builds one `Logic.Smt.Script` for a supplied `Preexecution σ`, its concrete metadata and a finite `List σ`. It shares the canonical integer RF-selector and coherence-clock declarations and the selector range assertions. A single disjunction then chooses among the **complete** conjunctions of witness and pinned ordinary RC11 checks built at each valuation. It cannot mix checks from different valuations. An empty list is unsatisfiable; duplicates are harmless.

The [public theorems](../../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Thms.lean) prove that a model holds iff it holds a single-valuation script in the list, using the same RF/clock values. Satisfiability is therefore equivalent to existence of both a listed valuation and a finite witness passing its base and ordinary CAT checks. With the Preexec metadata partition check, this is also equivalent to existence of a consistent `ConcreteRC11.run` report, with or without UB. The range conditions allow a common model to be decoded for every branch and prove that all branch terms evaluate to Booleans, even when a branch fails a check; the SMT evaluator does not short-circuit failed evaluations.

The regression uses a pre-lowered guarded read and no writers, and checks that [the finite Core body composer (#7898)](https://github.com/hiloopai/silmaril-lean/pull/7898) produces the supplied `Preexecution Bool`. The active-only domain is unsatisfiable; a model for the inactive valuation satisfies the union containing both valuations. The inactive read still has a bounded selector and a positive clock.

For a pre-execution already parameterized by `Fin k → Bool`, [`Logic.boolDomain`](../../../Silmaril/Logic/BoolDomain/Thms.lean) enumerates all Boolean assignments, including the single empty assignment at `k = 0`. `FiniteValuations.sat_boolDomain_iff` removes the list-membership premise for this domain: the script is satisfiable exactly when some Boolean valuation and finite RF/clock witness pass the same base and pinned ordinary RC11 checks. A two-bit regression with a guarded read and no writer rules out both equal-bit assignments and shows satisfiability over the full domain.

## Race readout from a union model

The union script declares only the RF-selector and coherence-clock integers. It has **no valuation cells and no guard or race cells**. [`Readout.extract_of_holds`](../../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Readout/Thms.lean) composes `holds_iff` with [`DecodedUB.extract_of_holds`](cerberus-bmc-preexec-smt.md). Given a model of the union and the partition check, it obtains some listed valuation `v` whose complete ordinary script the model satisfies. The model's own selector and clock cells then decode to choices with a consistent checked `ConcreteRC11.run` report at `v`. `DecodedUB.readout (m.fixed v) ρ` agrees with the checker environment, and the extracted UB view is the masked race projection of that readout. UB is not a rejection.

This is weaker than extracting the valuation or the race report from declared cells:

- `v` is chosen existentially through `holds_iff`, not decoded from the model.
- Its guard readout is the literal activity of `v`.
- Its race readout evaluates `v`'s compiled `race` terms in the model, so it is recomputed from the decoded witness at the chosen valuation.

The [regression](../../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Readout/Tests.lean) gives one model that satisfies both listed valuations of a guarded read, with race view `[(41, 92), (92, 41)]` at one and `[]` at the other. Determining the valuation and report from the model alone would need declared valuation cells constrained per branch, and a theorem that the branch holding is exactly the decoded valuation.

## Model-selected Boolean valuation

[`FiniteValuations.Selected.script`](../../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Selected/Defs.lean) is a separate script for `Preexecution (Fin k → Bool)`; `FiniteValuations.script` is unchanged. It keeps the selector/clock declarations, ranges and complete per-valuation bodies over `Logic.boolDomain k`. It appends one Boolean tag cell per key, named `b0`, `b1`, …, and prefixes each disjunct with literal tests of its own assignment.

The [theorems](../../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Selected/Thms.lean):

- `tagName_ne_name` and `declarations_nodup`: tags never collide with the `w…` witness names, and every name has one typed binding.
- `holds_iff`: a model satisfies the tagged script exactly when its tag cells are Boolean and it satisfies the unchanged fixed script at the valuation `decodeTags k ρ` those cells record.
- `extend`: overwriting only the tag cells (`encodeTags ρ v`) turns a model of the fixed script at `v` into a model of the tagged script that decodes to `v`, with every selector/clock cell unchanged.
- `restrict`: a tagged model, unchanged, satisfies the untagged union.
- `sat_iff`: the tagged script and the untagged union are equisatisfiable.
- `extract_of_holds`: composes these with `DecodedUB`, giving the consistent checked report and race projection at the decoded valuation.

The guard readout is still the literal activity of that valuation, and the race readout is still term evaluation at it. Neither is a declared output, and nothing here derives guard values or read payloads from Core or claims native correspondence.

The [regression](../../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Selected/Tests.lean) uses the guarded-read fixture with one key:

- One model satisfies the untagged union through both valuations.
- Two tag bindings of the same witness cells satisfy the tagged script and decode to different valuations.
- Their race views are `[(41, 92), (92, 41)]` and `[]` respectively.

The compiler takes `Preexecution σ` at the existing interface, with supplied metadata. It neither imports nor changes the Core composer; only the integration regression imports it. Boolean coverage does not select a carrier from Core or SSA, establish source realizability, or imply parity with an installed enumerator or solver. In the untagged union, the valuation choice is a semantic branch. The tagged script additionally declares the key values. Term size accumulates across valuations; this does not share CAT stages.

## Consequences in the SMT script room

The [consequence theorems](../../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Consequence/Thms.lean) use the existing [script room](../../../Silmaril/Logic/Smt/Institution/Defs.lean). Its sentences are whole scripts and its models are assignments. Every premise and the conclusion use the same assignment.

* `entails_iff` reduces entailment from the untagged union plus any background theory to entailment from each listed fixed script plus that theory. With an empty domain the union has no models and entails every conclusion.
* `selected_iff` preserves and reflects entailment between the tagged script and the exhaustive Boolean union when every declaration in the background and the conclusion belongs to the original selector and clock declarations. Restriction keeps the same model. Extension can write tag cells but preserves the declared witness cells, which suffices to transport the background forward and the conclusion back.

[Counterexamples](../../../Silmaril/Cerberus/Bmc/PreexecSmt/FiniteValuations/Consequence/Tests.lean) use zero events and one Boolean key. An integer assignment can satisfy the union while failing the tagged script. A background script requiring an integer at the tag name contradicts the tagged script while leaving the union satisfiable. The two entailment results concern Lean script semantics alone and require no partition premise. The separate checked-report theorem still requires the partition check.

```sh
lake build --wfail +Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Consequence.Tests \
  +Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Consequence.Audits \
  +Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Tests \
  +Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Audits \
  +Silmaril.Cerberus.Bmc.PreexecSmt.Tests +Silmaril.Cerberus.Bmc.WitnessSmt.Tests \
  +Silmaril.Cerberus.Bmc.WitnessSmt.Audits +tests.cerberus.BmcCorePreexec
```
