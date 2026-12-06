# Ordinary write-payload support capture

The separate write-payload sidecar retains the actual operands and support for the four Common `wval` equations in the pinned branch. It is a structural certificate, not yet a theorem about values in a satisfying valuation. It builds on the [active PNVI slot](cerberus-bmc-active-slot.md), the [signed-int setup capture](cerberus-bmc-target-bounds.md), and the [original memory capture](cerberus-bmc-memory-assertions.md).

## Producers in the actual BindLet list

The observer walks each actual raw write operand AST. It inventories the uninterpreted constants, except for the three setup terms identified by AST identity from the `Ctype.Signed Ctype.Int_` entries of the actual min, max, and unsigned maps. Each of the three ordinary writes has six remaining constants. For each it finds the unique actual constructed `BmcBind` producer by the equality LHS, descending through conjunctions and implication consequents; it retains the entire constructed term and the queued simplified term at the same original slot. The opt-in hook checks the simplified queue against the actual solver addition. It does not select terms by values observed after SAT.

| Write | Signed wrap remainder / width | Unsigned wrap remainder / width | Specified-field extraction | Loaded operand producer |
| --- | --- | --- | --- | --- |
| Prefix (1) | 69 / 70 | 71 / 72 | 74 | 76: `_510_512!73 = specified_Int(17)` |
| Yes (3) | 30 / 31 | 32 / 33 | 35 | 37: the existing full yes producer |
| No (4) | 15 / 16 | 17 / 18 | 20 | 22: the existing full no producer |

The synthesized initial write (0) has no producer in this slice. The arm producers reuse the *whole* checked pointer/payload clauses, including both the pointer sibling and the correct decision scope. The conversion support also retains the original scopes and the queued flattened disjunctions in exact order, including the different order in no-arm unsigned width (slot 18). The checker does not replace a disabled arm clause with an unconditional equality.

## Exact Common equations

The observer checks that each actual Common `wval` equality has the correct event AST and that its RHS is the actual `Loaded.mk_expr` applied to the simplified raw operand (AST identity, not rendered strings). It uses the GenericModel and returned `mem_bindings` queue checks for the actual equations. The four equations occupy GenericModel slots `248–251` and memory-queue slots `250–253` (writes `0,1,3,4`). The checker links those slots and the full typed raw operands and equation trees to the earlier captures. Typed source slots also have the corresponding literals `17,23,31`.

Both original and simplified conversion trees are retained. The raw ordinary operand contains the drop-continuation and signed-vs-Bool conditional, a specified test, the inclusive signed range test, and both signed and unsigned wraps (including remainder and width arithmetic). The Common RHS wraps the **simplified** operand in `loaded_ty_base(base_loaded_int(...))`: the signed-vs-Bool branch and false drop-continuation terms have disappeared, and subtraction in the wrap arm becomes addition of `-1` times width. Signatures, datatype tester constructor parameter, `get_Int` accessor, original/simplified wrap-body operand order, and both fallback arms are checked. The initial operand remains `unspecified_Int(signed int)` under the same wrappers, not a numeric payload.

## Remaining semantic proof

A follow-up must evaluate these exact installed and Common trees in the *same* valuation as the guard, setup and PNVI footprints, adding an interpretation of `wval` and the loaded-value wrappers. From queued satisfaction the prefix producer and the active full arm producer give their specified operands. Their field clauses then give `n = get_Int(operand)`. Under the actual signed-int setup bounds all three literals are in range, so the selected Common operand follows the in-range branch; neither wrap result nor an unspecified accessor value is needed for that consequence. Satisfaction of the unconditional Common equalities must then force `wval` for the prefix and the selected arm, and the unspecified initial `wval`. The inactive arm's producer and field/width clauses do not force its value; its Common equality still has to hold relative to its own operand. None of these value facts is yet assumed or derived by the capture/check. Full RF interpretation, source elimination and same-model extraction remain separate.

## Replay

Apply `write-payload-v1.patch` after the [pointer-support overlay](cerberus-bmc-pointer-support.md) in a disposable pinned checkout and build `make PROFILE=release cerberus-bmc`.

```sh
tools/cerberus-bmc/capture-typed-profile.sh --write-payload PATCHED_CHECKOUT NEW_OUTPUT_DIRECTORY
lake env lean --run tools/cerberus-bmc/CheckSkeletonCorrespondence.lean \
  OUT/typed.sexp OUT/skeleton.sexp OUT/provenance.sexp \
  benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz \
  OUT/guard.sexp OUT/dependencies.sexp OUT/memory.sexp OUT/bounds.sexp \
  OUT/same-loc.sexp OUT/pointer.sexp OUT/payload.sexp
lake build --no-cache --wfail +tests.cerberus.BmcWritePayload
```

Patch SHA-256: `aa718e4900fdfd1962ec8eb14fcfe21e29c92ab9296fedcec9a705708b555d86`. Fixture SHA-256: `e4ceb0a49a05072ac50ec9d1b232a19638e4414dcee556f2ad672d716ca5969e`.
