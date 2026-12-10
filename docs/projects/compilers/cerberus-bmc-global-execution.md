# Global-reader differential at the execution graph boundary

The stock [global-reader differential](cerberus-bmc-upstream-global-reader.md) checks debug output and a DOT graph. DOT is useful for rendering regressions, but it removes the initial row and can reduce edges. It is not used as evidence of an absent edge. The pinned Cerberus BMC executable does not expose a versioned execution witness: `MemoryModelCommon.extract_executions` enumerates SAT models, applies the blocking clauses, emits summaries, and calls `Kevin.pp_dot` on the projected execution records.

## Pre-render capture

At the same [Cerberus pin](https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a), [the opt-in patch](../../../tools/cerberus-bmc/global-execution-v1.patch) adds JSONL v1 at `GenericModel.extract_execution` in [`backend/bmc/bmc_conc.ml`](https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L2506-L2688). This is the enumerator's actual SAT model before blocking and DOT, not a second model query. On its existing display-filtered, guard-true domain **before initial-thread removal**, the hook evaluates every pair for `po`, `asw`, `rf`, `co`, and `same_loc`; it refuses non-Boolean queried cells. It decodes the evaluated address index and signed-`int` NA load/store payloads via Z3 accessors, with JSON `null` for an unspecified load/store value. It records the original `race_free` flag and the specified integer return from the same model. The runner separately requires normal completion, one reported execution, zero reported races, and the upstream no-VC-errors status. None of those solver statuses is a proof certificate.

The wire is a projection, not a full model dump. It does not contain filtered memops, inactive rows, raw source order, provenance, address maxima, clock numerals, `sc` (not queried by this extractor), derived CAT relations, race pairs, or individual VC results. It does not preserve type attributes beyond checking the signed `int` constructor. Missing fields outside the schema assert nothing. `po` here is the evaluated event relation, not an assertion about raw source order. In particular, the initial memory effect is not erased when comparing `co`.

## Checked singleton correspondence

`Staged.ExecutionV1.compareGraph` takes a model satisfying the original staged script. It range-checks and decodes the same witness slots, runs `GenericExtraction.Cached.extract` on that candidate, and checks exact finite sets under a checked bijection at each boundary. The ordinary thread map is separate from the event map; the initial class is compared explicitly. Address agreement is equality of the induced address partitions, not equality of address numbers. `same_loc` is also compared separately as a model relation. No SMT-LIB schema, blocking, CAT, Raw module, or corpus digest changes.

| Upstream | Lean | Observation |
| --- | --- | --- |
| `0` | `20` | Initial NA store, unspecified |
| `1` | `21` | Ordinary NA store, `17` |
| `2` | `22` | Ordinary NA load, `17` |
| ordinary thread `0` | ordinary thread `4` | All visible rows |
| address `38904` | local address `104` in typed replay | One address class, not address identity |

On the initial-inclusive domain, `po = rf = [(1,2)]`, `co = [(0,1)]`, `asw = []`, and `same_loc` contains all nine pairs. On the visible domain, `sb = rf = [(1,2)]` and `mo = []`, equivalent to the Lean pairs `[(21,22)]` under the renaming. This empty `mo` comes from the initial-thread mask, **not** from assuming no coherence based on DOT. The staged read agrees with upstream return `17` and, in the typed replay, the independent operational Core return `17`.

The default regression checks the captured graph against the existing solver-free staged fixture and rejects corrupted relations, return, address partition, renaming and wire envelopes. The opt-in live typed replay instead uses the genuine typed source capture, a separately pinned converter runtime, and a solver response independently validated by Lean. This checks correspondence for one bounded execution; it does not establish source equivalence, equality of the sets of accepted executions, upstream address identity, or a general startup theorem.

## First branching candidate-generation gap

The [branch fixture](../../../tests/cerberus/fixtures/global-reader-branch.c) first reads `g` to test `g == 17`, writes `23` or `31`, then reads `g` again. At the same bound and flags, upstream supplies one pre-render execution with active IDs `0,1,2,3,5`: guard load `2` reads `17` from store `1`, taken store `3` writes `23`, and final load `5` reads `23` from `3`; return is `23`. The capture has `co = [(0,1),(0,3),(1,3)]` and all six ordered pairs of the four ordinary events in `po`. The capture is on the active domain only, so it does not report the untaken arm's candidate row or its guard.

The singleton typed exporter already rejects the branched reader with `unsupported effect expression`. Even if supplied a faithful typed projection, `BodyRead.Wrapper.select` requires its inner body to pass `loadBody`; the current global bounded producer emits only initial, one prefix store, and one load, with one symbolic `global_read` and a fixed store payload. The first semantic gap is **before CAT**: generate a global-reader candidate with two distinct read sites, guard-dependent arm stores, and the final read, tying the guard to the first load's signed value in the same model. Preserve both arm occurrences and source paths even when inactive, and keep raw sequence and filtered `po` distinct. The captured five-row execution is a target for checking that producer, not permission to insert those five rows or assume the other arm infeasible. No claim is made here that the Lean branch is compiled or that a second branch outcome was proved impossible.

## Reproduction

Use the pinned environment in the [earlier differential](cerberus-bmc-upstream-global-reader.md), apply `tools/cerberus-bmc/global-execution-v1.patch` to a separate clean upstream checkout, then `make PROFILE=release cerberus-bmc`. The v1 capture hook is opt-in and independent of the typed-profile export patch.

```sh
OUT=/path/to/new/output-directory
tools/cerberus-bmc/capture-global-execution.sh /path/to/patched/cerberus "$OUT"
lake build --no-cache --wfail +tests.cerberus.BmcGlobalScalarInit \
  +tests.cerberus.BmcTypedProfile +Silmaril.Compiler.Core.Verified.GlobalReader.Initializer.Thms
lake env lean -DwarningAsError=true -DautoImplicit=false --run \
  tools/cerberus-bmc/CheckTypedProfile.lean tests/cerberus/fixtures/global-reader-typed-v1.sexp \
  benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz \
  /path/to/cvc5 "$OUT/staged.smt2" "$OUT/global-reader/execution.jsonl"
```

The runner checks the exact captures in the pinned environment and records commands and input/output hashes. The checked graph comparison itself abstracts from numeric address choices.

| Artifact | SHA-256 |
| --- | --- |
| Export patch | `c7be921a20d736cd64bd9842be73b68429e7e0d4b17274eb49bce08073ec7f6a` |
| Singleton C fixture | `9e8855dcc402dca6e8448441b2df2e6c7db3a8982997309c5c9029b35313e5e7` |
| Singleton witness | `f5f9320297e4a27e52b6198e0f6c96299e3f8e3cb2fe68e80952e126a61fa258` |
| Branch C fixture | `6da70ae0d28ff79352ab68a631ef4e9d7bf664b79e2af8dcd9f8f52c9b79ab1b` |
| Branch witness | `12b6a93576838b7da7ccf2dd5a7b8319b6de82cfc1ca175508a5bde1f35522a7` |
| Singleton DOT, unchanged from unmodified run | `30b28c9bceb5637f9f119182d3d9f9fabf83d7323d3f091d0d8972c15b5fc09f` |
