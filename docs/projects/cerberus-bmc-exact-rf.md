# Exact Common read-from clauses for the global branch

`ExactRf` refines the [Common memory attachment](cerberus-bmc-memory-assertions.md) for the pinned six-row global branch. It checks the two upstream implications, not an RF relation reconstructed from a solver answer. It does not use rendered graphs.

## What is checked

- The observer obtains the actual `Event` sort and `rf_inv` declaration from `MemoryModelCommon`. It checks both sides of the function signature by Z3 sort identity, enumerates the sort with `Datatype.get_constructors`, and checks that the nullary declarations match the six row declarations one-to-one by Z3 declaration identity. The Lean checker checks those declaration references in the same wire as the actual implications. It does not infer exhaustion from occurrences in the implications.
- The ordinary memory wire and the new wire have identical Common assertion data and AST tables. This is checked when linking so the RF observation attaches to the same typed rows, guard binding, and setup/PNVI/payload checks. The observer checks actual AST membership in the constructed Common/GenericModel list and in the actual appended memory queue.
- The two implications are at Common slots 180 and 181 (memory queue slots 182 and 183). The checker also matches all six type definitions (222–227), all six guard definitions (216–221), and the two `rval` definitions (246–247). Each `rval` RHS wraps that row's actual loaded operand as `loaded_ty_base(base_loaded_int(...))`.
- Each ordered implication checks the actual read guard, the `Store ∨ RMW` type test of `rf_inv(read)`, `same_loc(read, rf_inv(read))`, the full value clause, and the actual source guard. The offset in the indexed clause is `index(get_addr(read_pointer)) - index(addr(rf_inv(read)))`. The array arm is a wrapped `select` through the specified array accessor; the base arm retains the source `wval` itself.
- The value clause tests both indexed and unindexed source values for unspecifiedness. Its true arm tests that the read value is specified and bounds the actual `get_Int` projection by the signed-int setup symbols. Its false arm equates the entire wrapped `rval` to the indexed wrapped value. All int, pointer and array tester subtrees are checked, even when not selected. Testers carry the actual constructor declaration reference and accessors retain both symbol parameters and typed signatures.

`BmcExactRf` tests the linked capture, constructor reordering, and rejection of missing/extra/foreign constructors, wrong signatures, tester or accessor changes, reversed offset/location operands, substituted activation, a hard-coded initial source, and wrong `rval`, guard and event type definitions. The initial-source mutation tests *hard-coding* a source, not that selecting the initial store violates RF.

## Replay and scope

Use the pinned disposable overlay from [write-payload capture](cerberus-bmc-write-payload.md), apply `tools/cerberus-bmc/exact-rf-v1.patch` last, rebuild, and run `tools/cerberus-bmc/capture-typed-profile.sh --exact-rf OVERLAY NEW_OUTPUT_DIRECTORY`. The script checks the patch chain without changing the overlay and compares all captures to fixtures. Pass the new `rf.sexp` argument after `payload.sexp` to `CheckSkeletonCorrespondence.lean`.

- `global-reader-branch-exact-rf-v1.sexp` SHA-256: `31abccc958b2c422d63d41733e05445001c09fb05d7b2b380646b1c2ef849d12`
- `exact-rf-v1.patch` SHA-256: `eb5490f33025bf556189b13bec443c4be1858559319064862dd13c04aa5060cd`

This is a structural result only. It does not evaluate the RF clauses, require a particular source, or eliminate the unspecified initial store. The next step is evaluation under the shared guard/PNVI/write valuation and derivation of the active-source, offset-zero and specified-equality/unspecified-range alternatives. CAT source elimination and extraction from the same revalidated enumeration model are separate steps.
