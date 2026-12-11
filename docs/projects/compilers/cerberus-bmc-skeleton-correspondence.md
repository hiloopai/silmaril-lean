# Checked skeleton-to-typed correspondence

This increment pairs the [pre-SMT generator skeleton](cerberus-bmc-upstream-skeleton.md) with the actual [typed global branch](cerberus-bmc-typed-branch.md). It does not infer source paths from the order or kinds of generated rows.

## Provenance at emission

The opt-in `preexec-provenance-v1.patch` is applied on top of the skeleton overlay. `BmcConcActions.do_actions_e` starts at each real global-definition root and the selected procedure root. It follows effect-child indices through sequences, both `Eif` arms, `Ecase`/`End`/`Eunseq`, `Ebound`, and the substituted `Esave` body. At an `Eaction` leaf it records the effect path, original action location, actual enclosing symbol, generator UID and emitted action ID from that exact call to `intermediate_to_bmc_actions`. It does not use the transitive UID-to-action table, which also records enclosing scopes. An emitted action below an unsupported traversal (such as an expanded `Erun` or call) rejects rather than borrowing a path from the caller. The sidecar is joined by action ID at the same `do_file` boundary as the skeleton and requires one source leaf per emitted row.

`from-create` requires both a typed `Create` leaf and the `ICreate` emission case. This distinguishes the synthesized initial store from the explicit prefix store even though their original locations are identical. Source identity includes the symbol digest and number, rooted effect path, origin kind and location; the observed UID is checked unique, not identified with a typed source annotation. The sidecar retains the full rich location. The Lean checker compares its projected file/line/column endpoints, exactly as for the typed capture, and does not use cursor/preprocessor coordinates as matching keys.

## Executable certificate

`TypedBranch.Skeleton.check` prepares the shape from the paired checked typed capture and separately resolves every expected path to an actual action in the selected initializer or procedure body. It matches emission identities, not row indices or forms alone. `Certificate.proved` checks both endpoint domains, distinct IDs and rooted paths, function key, row polarity/form/initial partition, and exact renamed relation lists. `Certificate.bijective` proves existence and uniqueness of a binding for every action ID on both sides. `Certificate.byPath` gives the same guarantee indexed by the typed rooted path.

For this fixture the independent global paths are `[0]` (create) and `[1,1,0]` (explicit store); the four procedure paths match the existing typed checker. Reversing the row and sidecar lists and consistently renumbering every upstream ID is accepted. Swapping just the arm paths or swapping which emitted IDs carry the two provenances is rejected, as are a stale or missing path, wrong owner/reader key, a create mislabeled as an explicit store, and omission of the raw initial-to-prefix edge. Raw `po` (including the five initial-to-ordinary edges) and raw `ctrl` are checked against `Shape.source`; projected `po/asw/ctrl` are checked separately against `Shape.preexec`. Their list order is the pinned generator order, not an arbitrary sorting by emitted IDs.

The runner compares the original typed and skeleton bytes plus the provenance sidecar from the **same upstream invocation**. This is an observation from a pinned overlay, not an authenticity proof for arbitrary files provided to the Lean executable. Neither the checker nor the certificate claims that the named guard has the right value, that Lean and upstream share allocation identities, or that every upstream bounded candidate/result is represented.

## Guard work after the structural link

At the pin, `BmcZ3.z3_e`'s `Eif` case (`bmc_incremental.ml:1829–1835`) supplies the actual condition and its negation. That alone does not establish its value: `BmcBind.bind_e` for `Esseq`/`Ewseq` (`2515–2521`) binds the preceding effect result to the named condition; the `Ecase` and `End` cases emit guarded bindings and choice constraints. `BmcDropCont.drop_cont` separately computes the continuation flags used in `do_actions_e`'s sequence guards. The [guard-binding capture](cerberus-bmc-guard-binding.md) now observes the condition, its binding and scoped support, and checks the structural link to the two arm rows and the primitive guard load. The remaining proof must interpret the transitive guard slice: specified-load case, literal comparison, compare-to-zero and truth conversion, and the continuation tests at each of the six rows. For the admitted signed values prove the same arm choice and all required continuation flags, without assuming the unspecified fallback is dead by inspection of a SAT witness. No guard equivalence, VC or solver result follows just from the path bijection.

## Reproduce

Add `preexec-provenance-v1.patch` to the three overlay patches in the [skeleton instructions](cerberus-bmc-upstream-skeleton.md), in a disposable checkout. Rebuild as there, then run:

```sh
tools/cerberus-bmc/capture-typed-profile.sh --provenance "$DISPOSABLE_OVERLAY" "$NEW_OUTPUT_DIR"
lake build --no-cache --wfail +Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Thms +tests.cerberus.BmcSkeletonCorrespondence
lake env lean --run tools/cerberus-bmc/CheckSkeletonCorrespondence.lean \
  "$NEW_OUTPUT_DIR/typed.sexp" "$NEW_OUTPUT_DIR/skeleton.sexp" "$NEW_OUTPUT_DIR/provenance.sexp" \
  benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz
```

| Artifact | SHA-256 |
| --- | --- |
| Provenance patch | `af7f17b56b291855fc396283790b3eefc49d604c3c52b9ffe2ad6789dc1433d1` |
| `global-reader-branch-provenance-v1.sexp` | `3bde17a411f56fc4db93a019da399e8bd54f56e9325969f9652f82c66ec4496f` |
