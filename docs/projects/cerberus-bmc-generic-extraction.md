# Cerberus BMC: generic RC11 extraction view

This is the action-ID and metadata view of [`GenericModel.extract_execution`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2506-L2688) at `rems-project/cerberus@b3e11ea334e95359907d4abf9194f0e7fedc6c6a`, for the [concrete generic RC11 pipeline](cerberus-bmc-concrete-rc11.md). It does not use the separate legacy `RC11MemoryModel` extractor. See [definitions](../../Silmaril/Cerberus/Bmc/GenericExtraction/Defs.lean) and [pointwise theorems](../../Silmaril/Cerberus/Bmc/GenericExtraction/Thms.lean).

## Two masks

| View | Included vertices | Contents |
| --- | --- | --- |
| Blocking footprint | Guard-true vertices; hide Memop and Kill unless the display flag is on. **Keep initial vertices.** | Guard-true assertions by ID and the **positive** raw RF and co pairs on the included domain. No false guards or negative edge literals are added. |
| Reported execution | The same mask, with the initial thread removed. | Noninitial actions and their distinct threads, `sb` from **raw `po`** (not the CAT `sb` binding), raw `asw`, `rf`, `mo` from raw `co`, and `sc = []`. Derived outputs are the configured raw CAT primitives `addr` and `data`; UB pairs come from the evaluated `race` binding. `raceFree` says all reported UB lists are empty. |

The source first reduces its action map to guard-true events and [applies the display filter](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2529-L2576). It then [evaluates relations on their Cartesian product and removes initial endpoints from the report](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2609-L2655). The [guard, RF and co assertions](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2658-L2683) instead use the retained events and the pre-removal RF/co pairs. `BlockingFootprint` records that positive conjunction, not a negated solver blocker or a complete fingerprint of an execution. Neither mask restricts the earlier CAT evaluation universe.

## Materialized CAT reports

On the [staged three-event global reader](cerberus-bmc-global-scalar-init.md#staged-ordinary-rc11-variant), the original extractor timed out after successful SMT evaluation. Separate 23-second probes on the same decoded model completed partition and witness checks and resolved all 20 bindings without forcing their cells. The ordinary traversal then stalled in its first check, `coh` (`hb ; eco`); bypassing checks and directly observing the `race` binding also timed out. When probing individual matrices in source order, forcing `rfstar` took seconds and forcing `hb` did not finish within that probe. The delayed relation functions behind these observations can rebuild tabulated rows and preceding closure stages at lookup; resolving a name does not by itself materialize its matrix. These probes locate the work, not a general throughput benchmark.

[`Cat.Cached`](../../Silmaril/Cerberus/Bmc/Cat/Program/Cached/Thms.lean) promotes the finite evaluator previously used only by regressions. Each resolved binding and each closure pivot materializes a finite matrix before exposing a lookup function. `evalBindings_eq` and `evalChecks_eq` preserve the original bindings, errors and verdicts; `run_eq` proves equality of the **entire** `Program.run` result, including check labels, named outputs, UB observations, and `hb`. Report assembly itself is shared. These equalities do not appeal to the staged SMT compiler's ordinary-check theorem for UB or reporting.

[`GenericExtraction.Cached.extract`](../../Silmaril/Cerberus/Bmc/GenericExtraction/Cached/Thms.lean) is opt-in. It reuses the existing partition, witness and view assembly and is equal to `GenericExtraction.extract` for every input, including errors and rejected witnesses. The full three-event regression checks the exact report after `Script.Holds` on the same model. A separate two-event CAT regression exercises a nonempty named UB and output even with a failed ordinary check, as well as an unresolved diagnostic name. Neither test implements upstream execution replay; witness search and external checker comparison remain out of scope.

## Correspondence boundary

The correspondence is pointwise: assume unique original action IDs, matched thread tags and initial partition, and inputs that represent the source facts and relations as specified by the concrete pipeline. Under these premises, membership in the ID-level blocking relations is raw relation truth with both endpoints active and display-eligible; membership in the reported relations adds two noninitial checks. The underlying CAT run evaluates bindings on the full guarded universe; the report observes configured raw outputs and the resulting UB bindings on eligible pairs. OCaml map/set order is not a contract here: Lean enumerates actions and pairs in finite vertex order and deduplicates threads by first occurrence. Compare membership of actions, threads, and relation pairs, not exact order or ordering of IDs across implementations. The pinned output tags are retained as CAT `Output` values, not re-rendered OCaml names.

`extract` propagates a CAT error or returns the input rejection; for a checked but inconsistent candidate it returns `.inconsistent` **without** an execution view. A consistent candidate can still have reported UB and yields a view with `raceFree = false`. An execution view is conditional on supplied candidate facts and the checks implemented by the concrete pipeline, not on a full solver model. The record carries only original ID, ordinary thread ID and action form/order for each reported action. Evaluated locations and typed payloads, address pretty-printing, return values, and construction of solver assertions are absent. No witness search, bounded Core generation or SMT is performed.

The [regressions](../../tests/cerberus/BmcGenericExtraction.lean) show that an initial-to-ordinary RF pair appears in the blocking footprint but not the projected memory witness, exercise display and activity separately, and check raw co-as-mo, reported UB, and rejection of a CAT-inconsistent candidate.

```sh
lake build --no-cache --wfail +Silmaril.Cerberus.Bmc.GenericExtraction.Thms \
  +tests.cerberus.BmcGenericExtraction +tests.cerberus.BmcConcreteRC11 +tests.cerberus.BmcCat
bash scripts/check-layout.sh
```
