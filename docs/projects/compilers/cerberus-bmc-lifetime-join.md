# Same-run identity for the typed Load/Kill pair

This opt-in probe joins [the two typed post-SSA occurrences](cerberus-bmc-lifetime-typed.md)
to [the installed lifetime candidate](cerberus-bmc-lifetime-capture.md) in one pinned run.
It does not execute a Core memory operation in Lean, interpret an upstream lexical environment,
or claim `BodyRead.Prepared` correspondence.

| Role | Typed path | `Abmc_id` | SSA symbol number | Emitted action ID |
| --- | --- | ---: | ---: | ---: |
| Load | `[0,1,0,0,0,1]` | 219 | 509 | 5 |
| Kill | `[0,0,1,1,0]` | 209 | 502 | 4 |

The overlay selects both actual typed nodes in `BmcSSA` output. At `BmcZ3.z3_e` and
`BmcConcActions.do_actions_e` it checks that the selected occurrences are the same
nodes visited by the pinned traversals. It observes the UID-keyed intermediate entry and
its actual singleton emission, requiring an NA Load or non-dynamic Kill respectively.
It uses the emitted ID to reach the actual `event_map`, not a printed Event name or ordinal.

For lifetime candidate slot 0 the live observer compares the translated and emitted
pointer ASTs to the candidate operands and the pointer arguments recovered from the
completed provenance leaf. For each side it compares the Event from the real map to the
corresponding guard argument and the **ordered** forward-HB argument. Comparisons use
`Z3.Expr.equal` in the live solver context. Three live controls substitute the other
source node, swap Event references, and substitute the Kill pointer on the Load side while
keeping the Load ID. They use the existing references and never change the solver or VC.
The #9052 observer independently identifies the same candidate's positive AST at the
tracked aggregate input in that process. The new overlay does not change action production,
fresh names, VC construction, or the solver queue.

Lean checks the committed receipt's role and ID associations, reported equality classes,
and negative-control fields. The regressions reject a wrong source, action ID, pointer,
and HB Event association. This is a **consistency check**, not authentication: the authority
for identity is the live observer on the exact pinned binary. Printed AST IDs are local to
that Z3 context, not stable cross-run identifiers. Neither capture proves source semantics.

## Reproduce

Use [the pinned toolchain](cerberus-bmc-lifetime-capture.md) at
`b3e11ea334e95359907d4abf9194f0e7fedc6c6a`. Apply the following overlays to a clean disposable
Cerberus checkout in order, and rebuild the pinned BMC executable:

1. `tools/cerberus-bmc/typed-profile-v1.patch`
2. `tools/cerberus-bmc/lifetime-typed-v1.patch`
3. `tools/cerberus-bmc/lifetime-vc-v1.patch`
4. `tools/cerberus-bmc/lifetime-join-v1.patch`

From the Silmaril root with a fresh output directory:

```sh
tools/cerberus-bmc/capture-lifetime-join-v1.sh "$CERBERUS_PIN" "$OUT"
cmp "$OUT/typed.sexp" tests/cerberus/fixtures/lifetime-load-kill-typed-v1.sexp
lake build --no-cache --wfail +tests.cerberus.BmcLifetimeTyped +tests.cerberus.BmcLifetimeCapture +tests.cerberus.BmcLifetimeJoin
lake env lean -DwarningAsError=true --run tests/cerberus/BmcLifetimeCapture.lean "$OUT/lifetime.trace"
lake env lean -DwarningAsError=true --run tests/cerberus/BmcLifetimeJoin.lean "$OUT/join.trace"
```

For the observer-off control, replay the exact command in `$OUT/command` with only
`CERBERUS_LIFETIME_JOIN_V1` removed and a fresh typed output path. There should be no
`LIFETIME_JOIN` lines; the two parent captures and runtime summary should be unchanged.
The recorded two enabled replays matched both existing fixtures byte-for-byte and had
identical join receipts. Disabling the join kept the parent captures identical and changed
stdout only on the timing line (or not at all).

- Overlay SHA-256: `2e4639f59edbd852d64354aafba53b975ab6120a695dccced5284a1f29ff106f`.
- Recorded join receipt SHA-256: `f6c18cfe62d5f00ad520b3ebfbc1b6977c11526c69c113479ac523d20eafc0a8`.
