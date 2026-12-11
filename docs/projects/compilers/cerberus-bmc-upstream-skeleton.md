# Pinned upstream pre-SMT branch skeleton (v1)

This is an independent observation of candidate generation for `global-reader-branch.c`, not an execution JSONL projection, a reconstruction from Lean's six-row builder, or a typed-path correspondence theorem.

## Exact capture boundary

At Cerberus `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`, `backend/bmc/bmc.ml:235–253` enters `BmcConcActions.do_file`. In `backend/bmc/bmc_incremental.ml`, `do_actions_globs`/`do_actions_e` build actual actions and `Eif` traverses **both** arms (`4858–4944`). `do_po_e` (`4987–5072`) builds the action-ID order; `do_taint_e` constructs control edges from the guard taint to the arm actions (`5365–5380`). `do_file` (`5500–5558`, unpatched) adds global/function products, then calls `mk_preexec` (`5418–5461`). The observer runs **after `mk_preexec`, before `pp_preexec` and `BmcMem.compute_executions`**. It receives both the actual inputs and projected relations at this boundary. No activity, model, or display filtering has happened here. Earlier generator stages do construct Z3 terms and accumulate assertions; “pre-SMT” here means before constructing the bounded memory-model constraints, solver checks, model extraction and rendering, not before creating Z3 objects.

The versioned S-expression is a single record: pin/stage, selected function key, initial thread tag, ordered `(aid tid kind polarity guard)` rows, ordered initial and ordinary ID lists, input `raw-po` and `raw-ctrl`, and output `po`, `asw`, `ctrl`. `aid` is the actual generator ID, stable within this run and reproducible at this pin/configuration; it is not a typed occurrence path. The guard is the exact application tree of the accumulated Z3 Boolean expression for that row (no simplification). V1 admits Boolean literals, `and`/`or`/`not`, named Boolean constants and datatype tests on named datatype constants. Z3 symbol bytes are hex-encoded. The observer uses AST constructor/accessor APIs, including the tested constructor parameter of `OP_DT_IS`; it never parses or serializes pretty-printed Z3. An unsupported action or guard rejects the export. With the opt-in variable unset the observer does nothing.

## Findings and limits

- Reader key `484`; rows `0..5`; initial thread `-1` contains the create-generated unspecified store `0`; ordinary thread `0` has rows `1..5`. Arm stores `3` and `4` are both present and negative, sharing scope/continuation tests and using opposite polarities of the same Boolean symbol. The shared guard structure includes `Loaded_Int` specified/unspecified tests and continuation scaffolding. It is **not** Lean's direct signed equality predicate until the symbol's bindings and the admitted specified-value obligations are connected.
- The raw upstream order has **14** edges, including **five** `0 → ordinary` edges from the global/function product. `mk_preexec` drops those from `po` because the endpoints have different thread tags, and they do not enter `asw` (no parent relation). The projected nine `po` edges match Lean's unmasked six-row `po` list by row index. Comparing Lean's nine edges to raw upstream order directly would be wrong. There is no arm-to-arm edge at either upstream stage.
- Raw and projected `ctrl` are both `[(2,4),(2,3)]`. The checker keeps both relation stages and checks their projection. The fixture regression also checks rows, polarities, opposite guards, and exact raw and projected orders; malformed partition, row IDs, guard forms, and control edges fail closed.
- The [structural correspondence checker](cerberus-bmc-skeleton-correspondence.md) now checks a bijection to the actual typed occurrence paths via generator-side provenance. Still open: complete annotation/operand correspondence, the upstream guard binding table and its semantics, address/data dependencies, bound/unrolling and VC correspondence, and same-model result correspondence for this branch. The capture does not claim allocator/startup equivalence or candidate enumeration parity; it covers neither the parameter lane nor other syntax/threads/memory profiles.

## Reproduce

Use a disposable overlay, not the upstream checkout. With the existing [typed-branch toolchain and build instructions](cerberus-bmc-typed-branch.md), apply `typed-profile-v1.patch`, `typed-branch-v1.patch`, and `preexec-skeleton-v1.patch` in that order; build `make PROFILE=release cerberus-bmc`. The runner checks the pin and exact overlay content for these tracked sources and exports the typed and skeleton artifacts from **the same invocation**. It compares both against the committed fixtures. It still runs the original pipeline after the observation; the run's SAT status is not the source of any skeleton data.

```sh
tools/cerberus-bmc/capture-typed-profile.sh --skeleton "$DISPOSABLE_OVERLAY" "$NEW_OUTPUT_DIR"
lake build --no-cache --wfail +tests.cerberus.BmcBranchSkeleton
```

| Artifact | SHA-256 |
| --- | --- |
| C fixture | `6da70ae0d28ff79352ab68a631ef4e9d7bf664b79e2af8dcd9f8f52c9b79ab1b` |
| Skeleton patch | `01b5b54707e4cf23eb59cda1b000957879de46a1c3275edb3e87bfce2f54f7f3` |
| `global-reader-branch-skeleton-v1.sexp` | `3bb7fdb58f6038f7702d5b03a22051faf9a4f4bbcbb4c4c5c6673bcacb81977f` |
| Same-invocation typed branch fixture | `09133193b0ec9febfac0c48b88411d20c989702e8d1e31835246c4b166077c` |
