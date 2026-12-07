# Race-free reader: post-pop tracked VC installation

At [Cerberus `b3e11ea3`][pin], [`MemoryModelCommon.extract_executions`][loop] pushes a solver scope, checks and blocks executions inside it, then pops. At the [caller][vc], the race-free branch flattens `final_state.vcs @ final_state.mem_vcs` in that order, builds `not (and vcs)`, simplifies it and calls `assert_and_track` with a fresh `negated_vcs` constant. The later check operates on the restored base queue plus this tracked assertion, not on the queue containing the enumerator's blockers.

The standalone opt-in [observer patch](../../tools/cerberus-bmc/post-pop-vc-v1.patch) compares every pre-enumeration and post-pop assertion by in-context AST identity and slot. Immediately after the actual `assert_and_track`, before the VC `Solver.check`, it verifies the unchanged prefix and one new slot. It checks that the installed root is either the actual payload or an implication whose operands are the actual tracker and payload, and records which case occurred. It also retains the ordered VC inputs in the two source families, the constructed conjunction and negation, simplified payload and tracker. The observer issues no checks and does not alter the query or interpret the operands of a lifetime condition. With the observer disabled the original `assert_and_track` expression is unchanged. The enabled path allocates the fresh tracker before constructing or simplifying the payload, matching the pinned OCaml call’s right-to-left argument evaluation. It refuses a run without concurrent all-executions extraction.

## Observed writable-global reader

On the [existing fixture](../../tests/cerberus/fixtures/global-reader-branch.c), the two snapshots were identical at all **1,315** slots. The actual installed assertion was a **tracking implication** appended at zero-based slot **1,315**, yielding 1,316 assertions. The source-family inventory was **25 body VCs and 0 memory VCs**. The ordinary output reported one consistent execution returning 23, zero reported races, and `No errors found. :)` after checking VCs. A run with the observer disabled produced byte-identical DOT and the same stdout apart from elapsed time; an opt-in run with all-executions disabled rejected without emitting a sidecar.

## Portable checked slice

The diagnostic sidecar uses in-context AST IDs plus printed expressions. For the portable slice, the observer instead interns Boolean terms by their actual AST identity in a fixed first-occurrence traversal of the queues and VC roots. References are dense table indices, shared by every occurrence of a term within the slice. They are not global names and must not be compared to references in another receipt. The observer checks the actual conjunction and negation operands, tracker declaration, and installed implication before writing this wire. The checked [fixture](../../tests/cerberus/fixtures/global-reader-branch-post-pop-vc-slice-v1.sexp) is an unedited output of the pinned replay.

`PostPopVC.check` checks the full ordered restored prefix, the one appended implication at the claimed slot, its exact tracker and payload references, and the raw `not (and …)` over the ordered body-then-memory references. It treats the original assertions, VC operands and simplified payload as opaque Boolean leaves. `BmcPostPopVC` accepts the actual slice and rejects tracker and payload substitutions and slot mutations. Run `lake build --wfail +tests.cerberus.BmcPostPopVC`.

The checker trusts the observer’s link to actual Z3 objects, their Boolean sorts, and the provenance of the tracker from the fresh-constant call and the payload from `Expr.simplify`. It does not check freshness inside opaque terms or show that the simplified payload is equivalent to the raw negation. It does not recheck solver status, validate lifetime operands, or prove UNSAT or complete enumeration. The separate [enumeration receipt](cerberus-bmc-enumerator.md) provides no VC status evidence.

## From a restored valuation to the tracked query

The checkers at this boundary establish different facts:

| Evidence | What it establishes | What it does not establish |
| --- | --- | --- |
| `PostPopVC.check` | Exact ordered restored prefix, one appended implication, actual tracker/payload references, and raw `not (and (body @ memory))` layout. | Truth values, tracker activation, or simplification equivalence. |
| `Body3` and `Body1` | Body 3 is true in every valuation of its checked datatype projection. Body 1 is true when its checked equality at slot 172 holds in the same PNVI valuation. | Coverage of the other items, or an assignment linking the typed values to the actual aggregate model. |
| [Enumerator](cerberus-bmc-enumerator.md) and `Admission` | The enumerator observer revalidates the original assertion queue and readouts in its actual pre-block model; `Admission` checks selected typed readouts and evaluates its admitted slice strictly. | Neither supplies a shared, post-pop model interpretation for this VC slice. Receipt-local references from the two wires are not interchangeable. |

[`Aggregate.tracked_iff_remaining_false`](../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/PostPopVC/Aggregate/Thms.lean) states the reusable one-valuation result: if all restored assertions hold and the tracker is active, the tracked query holds exactly when a body or memory aggregate input not already proved true in **that same valuation** is false. These inputs are the ordered `final_state.vcs @ final_state.mem_vcs`: the body entries have already passed through upstream `do_vcs`'s per-item `Expr.simplify`. The theorem neither refers to nor establishes equivalence or correspondence with earlier unsimplified or source VCs. `Aggregate.Laws` explicitly requires the conjunction, negation and implication interpretations, and equality of the simplified payload and raw negation **in that valuation**. Queue membership is not tracker activation. To discharge body VC 1 from the theorem above, a replay must interpret restored slot 172 as its typed equality and connect its pointer value and positive VC result to this valuation; being a restored queue member alone does not supply that interpretation. The same truth reference must be used for each occurrence of an item.

### Same-run replay of the restored prefix

For the pinned reader, `SILMARIL_BMC_RESTORED_MODEL_V1="$PWD/restored.sexp"` selects the portable installation slice plus a restored-model readout. Use this flag alone in the reproduction below. The callback takes the **first** SAT model at `MemoryModelCommon.extract_executions`'s existing `Solver.get_model` in the same caller invocation; it makes no new `get_model` or `Solver.check` call. The callback is scoped to that solver, cleared on exit, and retains the model and actual assertion snapshot before extraction. After pop, the first-SAT and restored queues must match at every slot by AST identity. Each restored assertion must read literal true. The observer also reads the actual ordered body/memory inputs, conjunction, raw negation, and simplified payload on that same object, with completion disabled. Missing values, non-Boolean expressions, and residual symbolic results reject.

**Why the retained model has not been completed:** the standalone overlay does not co-apply the enumerator/admission/projection observers that perform completing cross-checks. On this pinned `GenericModel.extract_execution` path, both the local interpreter and its extraction callback call `Model.eval … false`; the new handoff takes no completing reads. The local model snapshot before extraction, after pop and after replay must be unchanged (an additional mutation check, not a substitute for the source audit). In a separate pinned-binding control, a completing read on an unassigned Boolean *did* populate the model so a subsequent `Model.eval … false` returned the filled value. A late `false` flag alone would not certify this policy.

Two runs revalidated all **1,315** ordered slots and read the **25** body inputs all true, with no memory inputs. The conjunction read true, raw negation false, and simplified payload false. The portable checker requires full ordered prefix readouts, checks the aggregate values and consistent aliases, and never fills absent values. Neither the tracker nor installed tracking implication is read or assigned by this replay. This is one retained enumerator SAT witness evaluated after pop, **not** a model of the later tracked check. There is no independent simplification theorem: raw and simplified agreement is per-model only. Still missing for the aggregate theorem's tracked-query interpretation are tracker activation and interpretation of the tracked implication in that valuation. The optional typed refinement below adds operand readouts for VC 1 and VC 3 only. No status or UNSAT evidence is carried by this readout.

The checked [readout suffix](../../tests/cerberus/fixtures/global-reader-branch-restored-model-v1.sexp) appends to the byte-identical installation prefix. Run `lake build --wfail +tests.cerberus.BmcRestoredModel`. Full joined wire SHA-256 `003746a0a51ec63df4c0f2c8718c2fb2a03967db30c5825e993f0ab27ffba316`; suffix SHA-256 `e742734393cce0368b1e9d55b34d8cf96cba25c80f097e636b44a4d9d647b7e8`.

## Reproduce

Use the [pinned build recipe](cerberus-bmc-upstream-global-reader.md#reproduce), applying `post-pop-vc-v1.patch` in the detached upstream checkout before building. No other overlay is required. In particular the separate lifetime observer is not co-applied; both may edit the same upstream call site. With `checkout` set to the absolute checkout path, run from a fresh output directory:

```sh
export CERB_INSTALL_PREFIX="$checkout/_build/install/default"
export SILMARIL_BMC_POST_POP_VC_V1="$PWD/post-pop-vc.sexp"
"$CERB_INSTALL_PREFIX/bin/cerberus-bmc" --nolibc --bmc=true --bmc-mode=c \
  --bmc_seq=false --bmc_conc=true --bmc_fn=read_g --bmc_max_depth=3 \
  --bmc_all_execs=true --bmc_output_model=true --bmc_debug=6 \
  --bmc-cat="$checkout/runtime/bmc/rc11.cat" /path/to/global-reader-branch.c
```

For the portable slice use `SILMARIL_BMC_POST_POP_VC_SLICE_V1="$PWD/slice.sexp"` instead of the diagnostic variable. This selects the typed wire without changing the solver calls or their order.

Observed SHA-256: patch `39d4153ad393c1e922a0b9ca6da512b983e97c97039c31633ee40b8e5829f101`; portable slice `fc6607aaf5d84ad4996675b98b574f379fa350c47854b197c15dc3c53796891e`; input `6da70ae0d28ff79352ab68a631ef4e9d7bf664b79e2af8dcd9f8f52c9b79ab1b`.

## Body VC 3: exhaustive constructor check

Set `SILMARIL_BMC_BODY_VC3_V1=1` **in addition** to the portable-slice variable to append a typed refinement to the same output. It observes body item **3** and restored queue entry **169**, not the lifetime list or later solver result. The observer checks the exact ordered `or (isSpecified x) (and (not (isSpecified x)) (isUnspecified x))` AST, including reuse of the first recognizer application under `not`. It compares the declarations to the actual recognizers of `LoadedInteger.mk_sort`, and the restored equality RHS to the actual specified constructor of that datatype with an integer field. The declaration identity, ordered arguments, and equality LHS are checked on the live ASTs. The three tests and left side refer to the same typed operand by AST identity, not by symbol name or field value. The reported field was 17, which is not assumed by the checker or theorem.

[`Body3.positive_of_check`](../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/PostPopVC/Body3/Thms.lean) proves that the checked VC is true in every `Loaded` valuation. The two recognizers are exhaustive on the shared operand, so the expression is `b || (!b && !b)`. The stronger `positive_of_vc` uses only the body-item check, **not** the restored equality. A mutation changing only the equality scrutinee rejects the join with the constructor and field unchanged, while the body-item check still succeeds. This tests provenance, not a counterexample to VC 3's validity. The result interprets the observed body item after individual VC simplification; it does not explain its source occurrence, validate individual or aggregate simplification, or prove UNSAT.

Two pinned runs reproduced the full wire byte for byte (SHA-256 `78e2c2c827431d90495d2a15c03f050be06ad94d5eb2afcdcf1a2bc13f97a0df`). The prefix matched the existing portable fixture byte for byte, so the regression stores only the appended [refinement](../../tests/cerberus/fixtures/global-reader-branch-body-vc3-v1.sexp) (SHA-256 `52a778c95cc669dc5d5bfc84aa47bce663c03d12a78cb5882a787f7d68b9425c`). Check with `lake build --wfail +tests.cerberus.BmcBodyVC3`.

## Body VC 1: validity from an installed premise

Set `SILMARIL_BMC_BODY_VC1_V1=1` with the portable-slice variable (instead of the VC 3 flag) to append the body item **1** / restored slot **172** refinement. In projection order, the actual VC is `and (not (isNull p)) (not (getProv p ≤ 0))`. The observer checks the actual ordered operators, the null recognizer and integer provenance accessor of the live PNVI datatype, and equality of their pointer arguments to the LHS at slot 172. The RHS must use the allocated-pointer constructor of that same datatype; the observer verifies its actual integer provenance field and its address sort. In this run that field was **1**. The checker compares the captured field and bound, rather than assuming those values or using printed names.

[`Body1.positive_of_binding`](../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/PostPopVC/Body1/Thms.lean) interprets the three PNVI constructors, null recognition and the allocated provenance projection. Addresses are opaque, and the provenance accessor outside the allocated constructor is left arbitrary. If the restored equality holds in the same valuation, the positive item holds. [`countermodel_without_binding`](../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/PostPopVC/Body1/Thms.lean) keeps the allocated tag and address but puts the provenance at the comparison bound, making the VC false and violating the equality. This is a typed countermodel to the **isolated** item, not to the rest of the queue. No source occurrence, load/kill lifetime condition, simplification equivalence or solver result is inferred.

Two actual runs reproduced the joined wire (SHA-256 `80dc8e5341c089c7f7a12466770be00e7e02232c41cacc0dff64c6deeebac1c7`). The unchanged queue prefix fixture and the [appended refinement](../../tests/cerberus/fixtures/global-reader-branch-body-vc1-v1.sexp) (SHA-256 `fe70a223046365727ec90eeb7ba68191f09796e1759b15edfa415cd93a3aa295`) are checked together by `lake build --wfail +tests.cerberus.BmcBodyVC1`. The controls reject altered equality/selector operands and a field that fails to exceed the bound.

## The two initializer producers in the restored witness

Use `SILMARIL_BMC_RESTORED_TYPED_V1="$PWD/typed.sexp"` by itself with the reproduction command above. It emits the installation slice, both checked body refinements, the restored-model readouts, and a typed suffix. The observer walks the actual typed global initializer, using its annotation UIDs and its lexical binders in the live translation maps. It compares each `final_state.bindings` root to its restored assertion and both producer terms to the actual equality sides using AST identity in the same Z3 context:

| Body item | BindLet → restored slot (zero-based) | LHS producer | RHS producer and expected sort |
| --- | --- | --- | --- |
| VC 1 | 79 → 172 | Pointer of `IStore` from `action_map` at Store0 path `[1,1,0]` | `expr_map` of Create at `[0]`; `Ptr_PNVI` |
| VC 3 | 76 → 169 | Loaded literal binder in `sym_expr_table` | `expr_map` of `bound` at `[1,0]` over its inner literal; `LoadedInteger.mk_sort` |

The observer reuses the body shape checks and reads both sides on the retained model, without completion. It requires actual ground allocated-pointer and PNVI-address constructors with integer provenance and index, or the actual specified-loaded-integer constructor with an integer field. The observed sides agreed: provenance **1**, address index **71288**, and loaded integer **17**. Neither the address number nor the literal is used to identify an operand. The live control substitutes the LHS for the RHS producer (distinct ASTs that read the same value) and checks that the adjacent true slot cannot stand in for the binding. The Lean regression also alters the producer or slot without changing the values.

[`RestoredTyped.pointer_bit` and `loaded_bit`](../../Silmaril/Cerberus/Bmc/GlobalScalarInit/TypedBranch/Skeleton/PostPopVC/RestoredTyped/Thms.lean) connect the existing body semantics to the Boolean bits in that same restored table. The PNVI theorem uses a typed interpretation agreeing with the decoded finite operands; VC 3's truth still does not depend on its literal value. Live identity, groundness and model origin are authenticated by replay, not by accepting a wire. This does not prove general Core translation correctness, emitted Store correspondence, Raw numeric addresses, simplification correctness, tracker activation, or UNSAT. No lifetime probe is co-applied.

Two runs reproduced the joined wire (SHA-256 `0e881c04f191c8011be14fb37090d826aec7b81dd03ce17fdf431b557f4e9ca6`). Only the [typed suffix](../../tests/cerberus/fixtures/global-reader-branch-restored-typed-v1.sexp) is new (SHA-256 `1c84b85fcfbb5c66c236cabd72ee5597286717ddbf549198d80016962ea42891`); the earlier slices match their existing fixtures byte for byte. Check with `lake build --wfail +tests.cerberus.BmcRestoredTyped`.

[pin]: https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a
[loop]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L1150-L1203
[vc]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc.ml#L410-L457
