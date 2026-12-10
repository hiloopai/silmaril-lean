# Generic RC11 race extraction from a pre-block model

[`ModelUB.checked_projection`](../../../Silmaril/Cerberus/Bmc/GenericExtraction/ModelUB/Thms.lean) connects a finite table of evaluated `getGuard` and `race` cells to the classification and UB fields of `GenericExtraction.extract`. On a checked candidate, a failed ordinary CAT check takes precedence and produces no execution view. Otherwise the result is `.undefined` exactly when the masked `race` list is nonempty, and `.accepted` otherwise. The execution exposes that exact list (in Lean carrier order) under the name `race`, with `raceFree` equal to its emptiness. `mem_edges_iff` gives the pairwise iff: each endpoint is active, displayed and noninitial, and the model cell is true. In particular, a true cell alone does not imply reported UB.

## Pin and premises

At Cerberus [`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`][pin], [`runtime/bmc/rc11.cat`][cat] declares `undefined_unless empty race as racy` separately from the ordinary checks. [`GenericModel.compute_executions`][setup] installs ordinary CAT constraints and bindings, not a constraint requiring no `race` pair. In [`GenericModel.extract_execution`][read], the extractor calls `Model.eval … false`; only `L_TRUE` counts as true. It selects guarded rows and applies the kill/memop display switch, takes their product, then [filters it by `race` and removes both initial endpoints][report]. Thus it tests emptiness *after* both masks. The Lean projection takes the intersection of the masks before selecting pairs; it identifies membership, not the OCaml map/product traversal order.

The caller must identify the same actions, tags, forms and display setting, and supply successful no-completion readouts from one pre-block model. `Agrees` requires equality of the full guard and `race` tables with the finite CAT interpretation on the same candidate; it is not a provenance or SMT-satisfaction checker. `ConcreteRC11.run = .ok (.checked r)` supplies the partition and witness checks and the actual pinned CAT report. Unique IDs are needed for the pairwise iff in original ID space. No correspondence is claimed for failed `Model.eval`, or for unmatched terms, rows or values.

This is per-candidate, not a theorem about the completeness of the [enumeration loop][loop], nor about the separate [negated-VC query][vc] or overall CLI return. In particular, `.accepted` here means consistent with no *reported* race; it does not mean absence of all Cerberus UB. The existing enumerator receipt remains unchanged.

[`BmcModelUB.lean`](../../../tests/cerberus/BmcModelUB.lean) instantiates the theorem on two unordered same-location stores with a Boolean guard. It also checks that a true raw cell cannot bypass the mask and that a stale guard table cannot supply the agreement premise. An injected CAT self-loop leaves both race pairs present, but consistency failure still precludes a UB execution view.

## Bounded SMT readout (no separate agreement premise)

[`PreexecSmt.DecodedUB.extract_of_holds`](../../../Silmaril/Cerberus/Bmc/PreexecSmt/DecodedUB/Thms.lean) discharges `Agrees` for the existing guarded finite witness script. It uses the script's satisfying model to decode RF/clock choices, then evaluates the existing guard terms and the named, compiled `race` binding in that same model. `eval_cells` proves that each evaluation succeeds with the expected Boolean. The named compiler follows the existing CAT resolver and prepared binding translation; it does not add race assertions. The [existing finite SMT example](../../../Silmaril/Cerberus/Bmc/PreexecSmt/Tests.lean) now also consumes this term readout for its report.

This is a Lean SMT-model theorem under the Preexec metadata partition check, not an identification of Lean's compiled terms with the upstream Z3 declarations or a revalidation of the upstream captured model. The upstream agreement premise still applies at that boundary; the later negated-VC query remains separate.

## One blocked successor

[`InitializedBlocking.extract_survivor_race`](../../../Silmaril/Cerberus/Bmc/InitializedBlocking/Race/Thms.lean) composes the checked insertion of one positive blocker with the race readout, on the initialized scalar profile. A model holding the appended script loses at least one old positive observation on the original blocking footprint, and its own report's `race` list and `raceFree` bit are determined by evaluating its guard and named race terms. Both conclusions use the same location, valuation and decoded successor choices. In particular, initial endpoints are not removed from the blocker merely because the race report hides them. The inserted assertion neither tests race freedom nor checks the earlier model's satisfiability (its selector range is supplied).

The scoped regression uses an initializer-RF model and a second choice selecting the ordinary store: the blocker term rejects the first model and accepts the second, and the second model yields a race-free report on this atomic fixture. A separate empty-footprint control checks insertion into the script and rejection of the original model. This is one step in the Lean script, not a correspondence for the installed upstream receipt, an exhaustive enumerator theorem, or a result about the later VC query.

[pin]: https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a
[cat]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/runtime/bmc/rc11.cat#L19-L40
[setup]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2459-L2502
[read]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2506-L2577
[report]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2606-L2683
[loop]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L1150-L1203
[vc]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc.ml#L438-L499
