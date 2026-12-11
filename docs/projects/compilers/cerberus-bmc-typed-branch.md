# Typed global branch profile v1

The `SILMARIL_BMC_TYPED_BRANCH` hook reads the actual `Result typed_core` from `Core_typing.typecheck_program` at Cerberus commit `b3e11ea334e95359907d4abf9194f0e7fedc6c6a`, before sequentialisation or BMC lowering. It exports a separate `$bmc_typed_branch 1` envelope. The [singleton v1](cerberus-bmc-typed-profile.md) envelope and hook are unchanged. Neither uses diagnostic pretty output. Both branches of `Eif`, both alternatives of every case, and both arms of `End` are serialized recursively, even where the accepted specified read cannot take them. The wire retains original base types, symbol occurrences, annotations and rich locations. Lean retains the complete wire tree, with the same explicit location projection as singleton v1. The export is capped at 128 KiB; Lean also bounds tree depth. This is a file projection, not a serializer for arbitrary Core or a complete runtime.

`GlobalScalarInit.TypedBranch.select` checks the whole reader spine. It checks the two equality scaffolds, the specified truth conversion and the unspecified fallback, the scoped Boolean binder selecting the two arms, the signed non-atomic load/store operands, both assignment results, and the existing return wrapper. It joins occurrences by key, checks local binder distinctness, and checks both negative-polarity stores before constructing the shape. It checks the captured `conv_loaded_int` declaration, including both cases, and joins the equality calls to its pinned `conv_int` callee (empty digest, key number 4). It does **not** import the `conv_int` implementation. The separate `Capture.prepare` step also checks the comparison and both store payloads against the supplied signed range and checks the ordinary initializer observations through `GlobalScalarInit.project`.

The effect-child DFS visits all alternatives, not just the taken arm. The selected typed body has these paths, distinct from wire-tree indices:

| Role | Path | Polarity |
| --- | --- | --- |
| Guard load | `[0,0,0,0,0,0,0,0,1]` | positive |
| Then store | `[0,0,1,1,0,0,0,1,0]` | negative |
| Else store | `[0,0,1,1,1,0,0,1,0]` | negative |
| Return load | `[0,1,0,0,0,1]` | positive |

`Reader.sites_eq` records the successful enumeration on the retained typed body. `Reader.body` supplies those paths and the three selected integers to the [existing verified branch producer](cerberus-bmc-global-branch.md). The producer, not the graph fixture, supplies activity, raw order and control dependencies. The regression constructs the candidate before consulting the upstream JSONL, checks the alternate arm using a changed typed comparison, and rejects inactive-arm scope and range failures. The optional solver replay checks all SAT replies independently in Lean and compares the recovered same-model graph; external UNSAT is only status.

## Reproduce

Use the pinned tool versions and build instructions in [singleton v1](cerberus-bmc-typed-profile.md). In a clean pinned Cerberus checkout, apply `tools/cerberus-bmc/typed-profile-v1.patch` followed by `tools/cerberus-bmc/typed-branch-v1.patch`, then run `make PROFILE=release cerberus-bmc`. From this repository run:

```sh
tools/cerberus-bmc/capture-typed-profile.sh --branch "$CERBERUS" "$OUT"
lake build --no-cache --wfail +tests.cerberus.BmcGlobalBranch +tests.cerberus.BmcTypedProfile
lake env lean -DwarningAsError=true -DautoImplicit=false --run \
  tools/cerberus-bmc/CheckStagedBranch.lean "$CVC5" "$SOLVER_OUT"
```

The capture runner records the exact flags (including pinned RC11), compares the result byte-for-byte, and runs only on request. It stages the C fixture as `global-reader.c` to preserve recorded locations. Use the separate [pre-render graph runner](cerberus-bmc-global-execution.md) to reproduce the JSONL with the graph patch.

| Artifact | SHA-256 |
| --- | --- |
| `global-reader-branch.c` | `6da70ae0d28ff79352ab68a631ef4e9d7bf664b79e2af8dcd9f8f52c9b79ab1b` |
| Baseline `typed-profile-v1.patch` | `7cf2d3ce6ac8514286607ea3a38f90d633de5395c4dc355d1b3910f2bb189dcb` |
| `typed-branch-v1.patch` | `7c1a56bf7022a65544bda0515ee2088a179a0ee4b448987669a114e34d8eff14` |
| `global-reader-branch-typed-v1.sexp` | `09133193b0ec9feb97fac0c48b88411d20c989702e8d1e31835246c4b166077c` |
| Pinned `runtime/bmc/rc11.cat` | `c303e6c95d9c12c685bc8fa40866c03b2efe2e66547091d58eb3048a83d14a1b` |

## Proof boundary

Selection is a checked syntactic projection, not an operational adequacy or whole-file erasure theorem. In particular, the normalized model admits only specified RF payloads; it does not give semantics to the source's unspecified nondeterminism or prove it unreachable in upstream execution. A follow-up theorem should start with the checked initialized memory and pinned runtime conversion at the selected keys: from an in-range specified guard load, show the actual typed/erased reader spine leads to the corresponding signed comparison, one negative store at its selected occurrence, and the final load and return in the resulting memory. This is distinct from all-model witness uniqueness, upstream startup/allocator adequacy, and enumeration parity.
