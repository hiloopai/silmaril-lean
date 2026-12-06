# Pinned upstream guard binding slice (v1)

This increment links the two arm guards in the [upstream skeleton](cerberus-bmc-upstream-skeleton.md) to one actual defining clause, using the [checked typed occurrence correspondence](cerberus-bmc-skeleton-correspondence.md). It does not prove activity equivalence or VC parity.

## Capture and assertion boundaries

- In the pinned `backend/bmc/bmc_incremental.ml`, `BmcZ3.z3_e` constructs `Eif`'s condition and its negation (`1829–1835`). `BmcConcActions.do_actions_e` looks up and uses these exact ASTs when it guards the two arms (`4893–4903`). The observer records them at that call, with the rooted path, procedure symbol key (including digest), effect UID and condition-expression UID. It rejects unrooted or multiple observed procedure decisions. The UIDs are generator observations, not guessed from a typed symbol number or from the name of a Z3 constant.
- `BmcBind` constructs bindings, with the original implication scopes from case and branch traversal. `BmcM.do_bindings` (`backend/bmc/bmc.ml:150–174`) separates the actual BindLet list from BindAssume and simplifies each list. The hook retains the actual BindLet list and its simplified counterpart only in capture mode. It matches the positive decision AST against the left operand of a direct equality in the BindLet list by Z3 AST identity. There must be exactly one such match. It exports that clause and a positive support slice reached through named left-hand sides, conjoined bindings, implication consequents, and intersecting XOR choice constraints. Selection does not flatten or discard implication scopes in the exported clauses.
- Each exported binding has a zero-based slot and two terms: the constructed BindLet and the term in the **same slot of the exact simplified list queued for `Solver.add`** (`bmc.ml:339`, before the first check). The observer runs in `BmcConcActions.do_file` at the same pre-memory boundary as the skeleton. It does not see solver state. The constructed `Eif` polarities and accumulated row guards are not themselves asserted facts. No `BindAssume`, return binding, memory obligation or VC is asserted by this capture. The support slice is not a completeness claim about any of those lists.
- The capture also observes the `Loaded_Int` value terms of the actual unfiltered `Load` actions. Term encoding uses Z3 AST, sort, numeral and declaration/parameter APIs with a pinned whitelist. It rejects unsupported terms, sorts and constructors. It does not render or parse Z3 pretty output. The retained row guards themselves still come from the separate skeleton, including the unmodified shared continuation/scope factors, not from a replay or the value of a SAT witness.

## Checked link and findings

`GuardBinding.decode` checks the envelope, the term grammar and datatype signatures. `GuardBinding.link` takes a `Skeleton.Certificate` and checks the rooted `Eif` at the selected procedure path, including that the checked arm paths lie under its true and false children. It binds both primitive load terms to their source sites by the already checked ID map. It checks a syntactic dependency from the raw decision RHS to the primitive guard load through the captured clauses, not a value equality. `Linked.armGuards` certifies that the named Boolean on the left-hand side of the queued clause appears positively and negatively in the two actual retained arm guards, with identical enclosing factors.

For this fixture the `Eif` path is `[0,0,1,1]` (effect/condition UIDs `486/487`), the direct binding is at slot `42`, and 23 supporting BindLet slots are captured. The queued RHS is an `ite`: a `Loaded_Int` tester on an intermediate named value selects the specified truth conversion or the `End` choice fallback. The tested intermediate value is not the primitive load term. A signed-value proof must use the actual scoped bindings between them. The regression rejects a stale branch path, polarity swaps, replacing the queued equality with a mere implication, wrong definition atom, duplicate slot, missing dependency support, swapped load terms and unsupported constructors.

Next, give semantics to the admitted fragment of the captured terms. Discharge the specified-load, cast/range, equality-to-literal, equality-to-zero and truth-conversion steps through the actual scoped obligations; show the unspecified-choice branch is irrelevant on admitted valuations. Separately evaluate the captured continuation/scope factors for every retained row, then prove conditional activity equality with the Lean shape for both decisions. Record any still-required range or memory-model premises, rather than treating missing clauses as true. Neither this link nor the canonical downstream branch proof proves whole upstream VC parity.

## Reproduce

Add `preexec-guard-v1.patch` after the four previous overlays in a disposable checkout and rebuild as described in the [correspondence instructions](cerberus-bmc-skeleton-correspondence.md). The runner compares all four captures produced in the same invocation.

```sh
tools/cerberus-bmc/capture-typed-profile.sh --guard "$DISPOSABLE_OVERLAY" "$NEW_OUTPUT_DIR"
lake build --no-cache --wfail +tests.cerberus.BmcGuardBinding
lake env lean --run tools/cerberus-bmc/CheckSkeletonCorrespondence.lean \
  "$NEW_OUTPUT_DIR/typed.sexp" "$NEW_OUTPUT_DIR/skeleton.sexp" "$NEW_OUTPUT_DIR/provenance.sexp" \
  benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz "$NEW_OUTPUT_DIR/guard.sexp"
```

| Artifact | SHA-256 |
| --- | --- |
| Guard patch | `c98620170bb631aeb1f76409073e03379d99d464aee1fd563ec643612badc26e` |
| `global-reader-branch-guard-v1.sexp` | `d88daf2bb7bfa2ccea230d1188aaa1e6d7dc17b71381c3ea40cbe9ffc322b085` |
