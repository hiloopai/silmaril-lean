# Raw and projected dependencies of the pinned signed-int branch

`TypedBranch.Skeleton.Dependencies` adds a dependency sidecar to the existing [typed, skeleton, provenance and guard captures](cerberus-bmc-guard-activity.md). The sidecar observer runs at pinned `BmcConcActions.do_file` immediately after `mk_preexec` and before the memory model constructs assertions. It serializes the actual `fn_deps` inputs and the actual `preexec` fields, as six separate ordered lists. It does not derive one from the other, inspect a model, or alter the other capture formats.

| Category | Raw upstream IDs | Projected upstream IDs | Typed IDs |
| --- | --- | --- | --- |
| Address | `[]` | `[]` | `[]` |
| Data | `[]` | `[]` | `[]` |
| Control | `[(2,4),(2,3)]` | `[(2,4),(2,3)]` | `[(22,24),(22,23)]` in the bundled replay |

Upstream `2` is the guard load, `3` the yes store, and `4` the no store. The loaded integer feeds the comparison and controls reachability of both stores; it does not supply their stored integers or select their address. Both store operands are literal data to the fixed selected global, and the suffix result load is outside the arms. Read-from is a memory relation, not a data-dependency edge. In the pinned `backend/bmc/bmc_incremental.ml`, `do_taint_globs` starts with empty taint; `do_taint_action` (5216 onward) obtains address taint from each pointer and store data taint from its value, while `do_taint_e`'s `Eif` rule connects the condition taint to branch actions. The only dependency fields of `deps` and `preexec` are `addr`, `data`, and `ctrl` (the commented `rmw` field is not emitted). Order and `asw` are already covered by the skeleton.

`mk_preexec` maps candidate endpoints to actions and filters all three dependency lists by membership in same-thread `po`, without using action guards (pinned lines 5418–5465). The sidecar checker validates endpoints, duplicates, function key, the stable filter, and the repeated control lists against the original skeleton. It then transports the entire raw input to `Shape.source` and the entire projected output to `Shape.preexec` using the checked source-site bijection. Raw and projected dependencies coinciding here is an observation, not a rule; a regression tests a hypothetical raw initial-to-ordinary edge that the filter removes, but that still fails typed raw correspondence. Additional regressions reject removal, relabeling/insertion, reordering, bad endpoints, and duplicates, and accept consistent non-monotone ID renaming. `StaticActivity` bundles these checks with the structural carrier/order and exact guard profiles. Its activity theorem still requires the valuation contract; static agreement does not imply address or payload value equality.

## Replay

Apply `preexec-dependencies-v1.patch` after the [guard overlay sequence](cerberus-bmc-guard-binding.md) in a disposable checkout of `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`. Build `make PROFILE=release cerberus-bmc`, then:

```sh
tools/cerberus-bmc/capture-typed-profile.sh --dependencies PATCHED_CHECKOUT NEW_OUTPUT_DIRECTORY
lake env lean --run tools/cerberus-bmc/CheckSkeletonCorrespondence.lean \
  OUT/typed.sexp OUT/skeleton.sexp OUT/provenance.sexp \
  benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz \
  OUT/guard.sexp OUT/dependencies.sexp
```

The patch SHA-256 is `20f91dc5e1f907fc2ae3ecf8fc662c1448cf4a4194cc4e2b513e16b93116340f`; the fixture SHA-256 is `c4e7562e1cbc4cffab9daeeb20de9db820c443ca69f01c3783447118bb9c8fe0`. Two independent invocations reproduced all five captures and left the display graph byte-identical to the guard-only run.

## Next boundary: actual memory assertions and extraction

The [memory assertion sidecar](cerberus-bmc-memory-assertions.md) attaches to the actual `GenericModel` path selected by `--bmc-cat`, not `C11MemoryModel` or the display graph. In pinned `backend/bmc/bmc_conc.ml:787–946`, `MemoryModelCommon.initialise` builds the action-ID-to-event map and binds event guards (with independent simplification), base/max addresses, and wrapped read/write payloads. `well_formed_rf` uses `rf_inv`, active-source and same-location requirements, and the indexed write payload at the read's offset. It splits the specified-payload equality case from the unspecified-write specified/range case. Capture the actual terms and their event identities before solving; distinguish address/provenance/index/span facts, initial unspecified payload, and ordinary specified payloads. This is where the admitted site's shared-address and payload obligations, currently not proved by static correspondence, belong. Keep the target signed bounds from `ImplFunctions.all_asserts` (`backend/bmc/bmc.ml:279`) separate from `BindLet` and from `mem_bindings` (`:353`). Check how those exact bound assertions connect to the shape instead of using nearby numeral values or observed model outputs.

`GenericModel.compute_executions` combines those common assertions with the loaded CAT constraints (`backend/bmc/bmc_conc.ml:2459–2502`). Downstream, `MemoryModelCommon.extract_executions` obtains a model on **each** enumeration check before blocking its execution (`:1150–1170`). `GenericModel.extract_execution` evaluates guard/address/payload and relations on that model, and evaluates the supplied return term on the same model (`:2506–2678`), before rendering. A result-extraction comparison must pair those observations from one revalidated reply, not mix an earlier pre-memory check, a later check, or pretty output with the current model. The sidecar captures the focused event and RF terms at the earlier boundary, but neither increment certifies same-model branch result extraction or VC parity.
