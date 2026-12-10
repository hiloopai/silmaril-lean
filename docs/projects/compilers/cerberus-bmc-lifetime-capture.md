# One installed lifetime VC at the Cerberus pin

The [direct C probe](../../../tests/cerberus/fixtures/lifetime-load-kill.c) ends a local object's scope before reading the initialized global `g`. The standalone [observer overlay](../../../tools/cerberus-bmc/lifetime-vc-v1.patch) applies to Cerberus [`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`][pin]. It is intended for a disposable checkout, not for co-application with the enumerator, post-pop or typed-profile overlays. The recorder explicitly enables it with `CERBERUS_LIFETIME_V1=1`; the capture state is cleared at entry to each `bmc_file`.

## What was observed

- In [`Common.initialise`][vcs], ordinary NA Load **5** and Kill **4** are the ordered source pair at `memop_vcs[0]`. The original `List.map` and positive formula construction are unchanged for every pair. The observer reads arguments of the completed selected AST rather than reconstructing operands. It retains the positive Z3 formula, Event constructors `|#E_5|` and `|#E_4|`, and pointer terms `_490_509!86` and `_486_502!79`. The ordered conjunction has the two guards, distinct events, negated forward `hb(5,4)`, and intersection of the two singleton provenances; the positive VC is its negation.
- The observer finds that same positive AST by Z3 `Expr.equal` at slot **13** of the list fed to `simplify(not(and vcs))`. After the real [`Solver.assert_and_track`][install], the last solver assertion (slot **1273**) is AST-equal to the implication from `negated_vcs!143` to that simplified aggregate. The tracker is allocated before constructing and simplifying the payload, as in the pinned call's right-to-left evaluation. This is not a separate solver assertion of the positive VC, nor a claim that simplification leaves the positive AST as a literal subterm.
- The observer uses one already-returned model, **before enumeration/blocking**, with `Model.eval … false`. Both guards are true, `hb(5,4)` is false, and the pointers are PNVI `(provenance 1, index 32288)` and `(provenance 2, index 32284)`. Their provenance intersection is false, so the positive VC evaluates to true. This is not a model of the later negated-VC query. The unmodified pinned binary produced the same summary for the direct probe: one consistent execution, no races, return `specified_Int 17`, no reported VC error.

## Reproduce and check

Set up the [pinned upstream toolchain](cerberus-bmc-upstream-global-reader.md#reproduce) (OCaml 4.14.1, Dune 3.23.1, Lem 2026-05-01, and source-built opam Z3 4.13.3). From Silmaril's root, using a disposable clean checkout at the full pin and a fresh output directory:

```sh
git -C "$CERBERUS_PIN" apply "$PWD/tools/cerberus-bmc/lifetime-vc-v1.patch"
tools/cerberus-bmc/capture-lifetime-v1.sh "$CERBERUS_PIN" "$OUT"
lake build --no-cache --wfail +tests.cerberus.BmcLifetimeCapture
lake env lean -DwarningAsError=true --run tests/cerberus/BmcLifetimeCapture.lean "$OUT/lifetime.trace"
cmp "$OUT/lifetime.trace" tests/cerberus/fixtures/lifetime-load-kill-v1.trace
```

The recorder checks the full source commit and exact tracked overlay, builds the binary, and records the command, exit status and input hashes. It saves raw logs outside the repository; the committed [sanitized trace](../../../tests/cerberus/fixtures/lifetime-load-kill-v1.trace) contains only the designated pair, its terms, the selected pre-block evaluations, and the two queue observations. Two runs reproduced it byte-for-byte. A run of the patched binary with the observer unset emitted no lifetime lines and matched the enabled and unmodified runs' summaries. SHA-256: trace `0d8c910ad9160e825bbd802c5d7d5a794a4d6412bbb24752d757880f9191509d`; overlay `4486df06cbaa56a483e5324138d5ea46c8083547a7abb6fcfb0415b8dc53d098`; C input `effb93b53dbedfb803281b004dcb4f5f2155b203ae45c50f35db4b6d087f8cc4`.

The Lean checker is deliberately bounded to this wire. It checks the ordered formula and its attached guard, pointer and HB operands, then independently computes provenance intersection and the positive VC using `InitializedLifetime.pair` on the decoded observations. Its negative regressions reorder the positive conjunction, swap HB orientation in both formula copies, change the installed pair, and falsify the provenance and VC bits. **Validation is not authentication:** an accepted trace is internally consistent. The identities, membership/equality observations and common-model origin come from the instrumented replay, not from accepting a text file.

## Gap to `BodyRead.Prepared`

The first mismatch is the procedure-body root. In the direct probe's typed Core dump, `read_g` starts with a **named strong pointer bind whose RHS is `create`** for `local`. [`BodyRead.loadBody`](../../../Silmaril/Cerberus/Bmc/GlobalScalarInit/BodyRead/Defs.lean) tests the whole body for a named **weak** bind from `pure(g)` followed immediately by the load. The latter subexpression exists in this replay but is nested under the return-value `bound`/strong-bind continuation after the local initialization and Kill; the root fails before BodyRead's pointer evaluation check. The first attempted probe with a separate caller instead terminated during `BmcInline` (`fn_sym ?_492 not found`) before reaching a candidate inventory.

A bridge needs an occurrence-indexed reader receipt for that nested weak bind, with a scope/evaluation proof through the enclosing initialization, cleanup and return spine. It must then join the exact source load and Kill to their retained post-SSA operands and installed Events in the same valuation, preserving the observed guard and forward HB cell. This capture does not provide that receipt or a theorem for a `BodyRead.Prepared` instance.

[pin]: https://github.com/rems-project/cerberus/tree/b3e11ea334e95359907d4abf9194f0e7fedc6c6a
[vcs]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc_conc.ml#L1042-L1061
[install]: https://github.com/rems-project/cerberus/blob/b3e11ea334e95359907d4abf9194f0e7fedc6c6a/backend/bmc/bmc.ml#L449-L456
