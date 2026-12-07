# Structural assertion slots for the standalone lifetime Load

The [result-spine reference-class receipt](cerberus-bmc-result-spine.md)
checks native AST identity but does not re-index the assertion list in Lean.
This companion sidecar transports the Common `rval`, BindLet, guarded
integer-destruct and return assertions as typed syntax. Its sparse assertion vector is taken from
`Solver.get_assertions` at the original SAT checkpoint, with holes for
untransported roots. Slots stay zero-based in that original order: Common
378, BindLet 100, guarded destruct 98, and return 129 in the pinned replay.
Hole positions are not repacked. The native observer uniquely locates the four roots by
`Expr.equal`.

`ResultSpine.Assertions.check` uses the shared `MemoryAssertions` term-table
decoder and typed `ExactRf.matchesTree` matcher. It indexes the actual
transported assertion vector, then checks the complete expected Common and
BindLet shapes against the independent Event/scalar/receiver referents. For
return it checks the exact equality of the original `ret_expr` and the
separately obtained, normalized translation of the inline converter from
`expr_map`. It also checks that the converter's specified-integer tester
uses the same receiver.

`Converter.check` goes further: it matches the full return RHS against an
independent typed converter tree. This includes both signedness branches,
the `-1` literal, all `ite`/range/`add`/`mul` nodes, and the exact unspecified
signed-int constructor. The guarded destruct equality is checked separately:
for a `specified_Int` receiver it binds the numeric local to the `get_Int`
accessor. A foreign branch-local name fails the structure check even when
that branch is not used by an in-range result.

`Converter.return_of_read` proves the captured return evaluates to
`specified_Int z` for arbitrary `z` under one valuation in which the Common
payload is `specified_Int z`, the signed-int `ivmin`/`ivmax` bound `z`, and the
four actual assertions evaluate to true. It reuses the existing strict typed
arithmetic and datatype interpreter, not the six-row `ReturnJoin` slice,
read selector, or retained model. The bounds and specified read are explicit
premises, not facts inferred from a sample. The theorem does not require
satisfaction of the inactive modulo constraints or assert an out-of-range
result.

The regression changes only the return ordinal to the actual BindLet slot,
leaving the queue and referents unchanged. Both real equalities are true in
the original checkpoint, but the structural check rejects the BindLet in
the return role. The checker validates the transported syntax and its
slot links; it does not authenticate a native sidecar or assert anything
about the holes.

## Replay

Use the full result-spine patch stack documented above, then apply
`tools/cerberus-bmc/lifetime-spine-assertions-v1.patch` and then
`tools/cerberus-bmc/lifetime-spine-converter-v1.patch`, and rebuild the pinned
`backend/bmc/main.exe`. Enable the existing result-spine observer as
usual, additionally setting `SILMARIL_BMC_LIFETIME_SPINE_ASSERTIONS_V1` to a
new output file. The existing environment switch deliberately keeps its
`_V1` suffix even though this patch emits wire version `v2`. Compare the file with
`tests/cerberus/fixtures/lifetime-load-kill-spine-assertions-v2.sexp` and run:

```sh
lake build --no-cache --wfail +tests.cerberus.BmcLifetimeSpineAssertions
```

The v2 sidecar extends the existing value checkpoint observer only. It does
not hook the enumerator, extract candidates or blockers, assert a control
term, do an extra SAT check, or complete the model. Two enabled replays
match byte-for-byte; a disabled replay emits no structural file and leaves
the spine and value traces unchanged.

## One checked extraction (wire v3)

Apply `tools/cerberus-bmc/lifetime-spine-sample-v1.patch` after the converter
patch to extend the **same** sidecar, under the same `_V1` environment switch.
The v3 sample comes from original enumerator SAT iteration 0, immediately
before `extract_execution`; it is not the separately acquired
pre-enumeration solver model. Before reading the sample, the observer checks
that the full assertion vector still agrees in original order by
`Expr.equal`. It reads the Common payload, supported free constants and the
four assertion truths without completion. It identifies `c.ret` with the
original extractor input term, reads it before extraction, and checks that
its ground value is the returned execution field. It writes the sidecar
only after that handoff and before blocking. No comparison to the Raw
result is performed by the observer.

Lean decodes the typed constants and reevaluates all four roots in one
valuation. It checks the shared signed-32 target bounds against the sample
and checks the sampled Common payload against the value obtained by the
independent Raw Load at the initialized footprint. `Snapshot.certify`
then produces a proof that the reported extracted result equals that Raw
operand, using `Converter.return_of_read`. Changing just the extracted
integer or the independent input makes the checker fail. The four wrap
locals have no strict ground readings on this in-range path; their entries
are explicitly `unobserved`. The Lean regression checks two arbitrary
extensions for those inputs; this is not a universal extension result.
The extension values are not observations or Z3 model completion. No
modulo assertion is added or used.

Compare the v3 sidecar with
`tests/cerberus/fixtures/lifetime-load-kill-spine-assertions-v3.sexp` and build
`+tests.cerberus.BmcLifetimeOrigins` (which runs the independent Raw probe
and feeds the resulting Load operand to the certificate). This is a
checked one-sample consequence conditional on the native transport and the
independent source run, not an all-path or all-result theorem.
