# Ordinary write-payload support capture

The separate write-payload sidecar retains the actual operands and support for the four Common `wval` equations in the pinned branch. It is a structural certificate; the [semantic theorem](cerberus-bmc-write-payload-semantics.md) interprets those equations separately. It builds on the [active PNVI slot](cerberus-bmc-active-slot.md), the [signed-int setup capture](cerberus-bmc-target-bounds.md), and the [original memory capture](cerberus-bmc-memory-assertions.md).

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

## Semantic link

The separate interpretation uses the *same* valuation as the guard, setup and PNVI footprints, adding `wval` and the loaded wrappers. The structural check itself assumes no `wval` fact. The value theorem uses queued satisfaction and actual setup bounds to select the in-range conversion; it leaves the inactive arm tied only to its own conversion and Common equation, not to its disabled literal. Full RF interpretation, source elimination and same-model extraction remain separate.

## Installed store producers in the return-prefix valuation

`Admission.StoreBinds.joint_of_selected` checks the 18 simplified producer
roots in the existing Admission slice against the checked write-payload
receipt and Enumerator's iteration-0 slot inventory (function 484). It
matches complete typed trees across the two term tables and checks the
solver ordinal, BindLet-local index and pre-block queue occurrence. The
absolute solver ordinals are:

| Store | Covered roots |
| --- | --- |
| Prefix E1 | 162–165, 167, 169 |
| Yes E3 | 123–126, 128, 130 |
| No E4 | 108–111, 113, 115 |

All 18 evaluate to true in the **same** `ReturnJoin.Prefix.extend`
valuation that satisfies the twelve return-prefix roots and returns
`specified_Int 23`. No additional assignment is written by StoreBinds.
The seed supplies guard, pointer, integer and payload values via the
existing source semantics; unobserved arithmetic coordinates are explicit
extension choices, not reconstructed solver values. The inactive no-arm
conjunction retains its decision disjunct and both typed siblings. This
check is for the producers, not a new proof of all Common `wval` roots.
The regression moves the yes pointer while keeping the original return
at 23: root 130 becomes false. It also substitutes the still-true no
producer at 130; the exact tree check rejects that substitution.

### Residual BindLet audit (not a certificate)

A diagnostic evaluation of the pinned Admission fixture on absolute
slots 101–173 returned true for 32 roots and `none` for 41 under
`Admission.strict`, with no false roots. The missing values are:

| Absolute solver ordinals | Strict replay gap |
| --- | --- |
| 102–105, 108–111, 117–120, 123–126, 136–143, 146–153, 158–159, 162–165 | Unobserved conversion widths/remainders, including the comparison's nested conversions. The strict DAG evaluator visits operands even when the branch does not constrain them. |
| 132, 135 | Unobserved `seq_0`/`seq_1` Booleans used by the comparison/decision. |
| 115 | The inactive no-arm pointer is a special null observation, not a regular pointer value in the strict table. The guarded root holds in the existing PNVI extension; this does not identify null with the global pointer. |

The same diagnostic with the return algebra and its existing valuation
extension returned true at 101–169 and 173. It returned `none` at
170–172: 170/171 use `__alloc_max`/`__alloc_min`, and all three use the
named PNVI base address, which the return algebra does not denote.
Their successful strict replay is not a join to the shared PNVI valuation.
Outside the 18 proved here, the **55** BindLet roots still need attachment
and satisfaction in that shared valuation: 101–107, 112, 114, 116–122,
127, 129, 131–161, 166, 168, and 170–173. This includes duplicate and
comparison conversion families, auxiliary/decision roots, trivial roots,
and allocation/alias producers. No root-exhaustiveness, solver-status,
or post-pop claim follows from the diagnostic.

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
