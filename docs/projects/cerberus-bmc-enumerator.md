# Pinned writable-global enumerator receipt

This is the first implementation increment of the [same-model receipt design](cerberus-bmc-enumerator-receipt.md). The observer is opt-in on a disposable Cerberus overlay. It neither changes the original solver requests nor obtains a separate model to stand in for the enumerator's model.

## Original slots and return construction

At each original installation site the observer retains the actual `Expr.expr` inputs and compares the complete `Solver.get_assertions` snapshot by AST identity in order, including duplicate occurrences. Observed by category in this run:

| Installation source | Slots |
| --- | ---: |
| Initial solver snapshot | 0 |
| `ImplFunctions.all_asserts` | 60 |
| `BinaryExponFunctions.all_asserts` | 33 |
| Simplified installed `BindLet` | 81 |
| Installed return bindings | 2 |
| `mem_bindings` | 1,139 |
| Tracked `BindAssume` | 0 |
| **Original total** | **1,315** |

For tracked inputs the observer retains both each original payload and its actual tracking literal, verifies the installed slot is that payload or the corresponding tracking implication, and checks the payload separately from the installed snapshot. The admitted fixture has no tracked assumptions; the separate false-payload control exercises the obligation without adding a fake assertion to the enumerator. No original enumeration-scope slot is omitted here. The checkpoints and later negated-VC query are distinct and are not revalidated or covered by this receipt.

`do_ret_cond` captures the actual `BmcRet.do_file` return expression and the two constructed roots, separate from the two simplified installed roots. The typed AST table carries those refs and the return values, tracked terms if present, and the actual blocking roots. The rest of the queue is retained in-memory as original `Expr.expr` objects and emitted by identity/slot, **not** as a standalone serialized SMT input. The observer checks the `mem_bindings` construction-to-installation identity and the selected CAT assertions' memory-relative and absolute solver slots. Previous wires are unchanged.

## One enumerator model, before blocking

The observer uses the object returned by the enumerator's own `Solver.get_model`. Every recorded extractor evaluation must come from that same object. Before adding the block it checks the exact original queue plus any preceding blockers, and re-evaluates every assertion and original tracked payload in that model. It compares the extractor's actual no-completion results with completion on those same input ASTs. All **1,315** assertions were true without completion (also checked with completion), and all **199** extractor readout occurrences agreed across completion modes.

The return expression passed to extraction must be the original constructed expression. Its evaluation is checked against **that same call's** `execution.ret` by AST identity, and the result's constructor identity, sort and integer numeral are checked. In the observed iteration the result is **`specified_Int 23`**. The observer also checks that the actual `execution.z3_asserts` is true in that model, verifies its typed `not` complement, and checks that exactly that blocker is added at the next slot. This increment does **not** yet check that the blocker denotes the intended projected graph. The residual run recorded `unsat-status`; `unknown-status` is kept separately, not treated as success or conflated with UNSAT.

This is runtime evidence of one real enumerator model and its typed return, not a Lean theorem transporting it to the local valuation. The Lean checker checks bounded wire structure, local identity consistency, CAT/queue slot joins, typed return constructor and value, and block history; it does not independently evaluate the 1,315 assertions or prove that an arbitrary receipt was emitted by Z3. The actual projected graph, blocking content compared to that graph, the return-expression-to-primitive/Raw join, and any claim of enumeration completeness remain separate.

## Replay and controls

Apply `tools/cerberus-bmc/enumerator-v1.patch` after `cat-source-v1.patch` and rebuild the pinned overlay. Run `tools/cerberus-bmc/capture-typed-profile.sh --enumerator OVERLAY NEW_OUTPUT_DIRECTORY`; the optional `--enumerator-probes` also checks rejection of a reordered original slot, the real earlier checkpoint model, an evaluated result substituted for the return source, a false tracked payload with a true tracking implication, and a stale blocker substituted at its slot. The probes do not alter the original solver queries. `BmcEnumerator` separately tests certificate mutations. After `cat-source.sexp`, `CheckSkeletonCorrespondence` accepts the optional `enumerator.sexp` receipt.

- `global-reader-branch-enumerator-v1.sexp` SHA-256: `dd5a7d35f6892010d39b1720f6487b395c50005627e6a3b0d8986f5d4723bcb8`
- `enumerator-v1.patch` SHA-256: `96a1541567ccaff5d59e80f1a8add587b53afaa3bc212b875474197d19fdef20`
