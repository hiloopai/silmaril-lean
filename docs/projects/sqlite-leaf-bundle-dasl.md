# Replay SQLite leaf bundles through DASL v1

The typed bundle producer attempts four SQLite 3.54.1 leaves on each pinned
artifact. The integration projects its translated offers into one canonical
DASL v1 translation record per artifact. Lean checks the saved wire against
a separately selected manifest and resolves each target to the producer's
typed IR. The existing register, acyclic CFG and buffer checkers decide
those bodies. [Typed bundle](sqlite-leaf-bundle.md) ·
[DASL v1 record and tactic](sqlite-translation-record.md)

| Pinned profile | Accepted | Missing | Unsupported |
| --- | ---: | ---: | ---: |
| GCC `-Og` shared object | 4 | 0 | 0 |
| GCC `-O2` shared object | 2 | 2 | 0 |
| GCC `-O0` shared object | 0 | 0 | 4 |
| GCC 14 `-O2 -fno-inline` ET_REL | 4 | 0 | 0 |
| **Total** | **10** | **2** | **4** |

The ten accepted rows exercise one straight-line register body, five
acyclic CFGs and four buffer bodies. The `-Og` `sqlite3_setlk_timeout`
CFG includes a conditional branch and two return sites.

## Reproduce

Run from the repository root with the pinned Lean toolchain, Python 3 and
the GCC environment from the typed bundle guide. GCC `14.2.0-19`, binutils
`2.44-3` and libc6-dev `2.41-12+deb13u4` on Debian 13 reproduce the ET_REL
pin. The command verifies the amalgamation hashes before compiling it and
checks the resulting object's whole-file SHA-256 before reading any rows.

```sh
python3 -IB tools/sqlite-leaf-bundle/dasl.py --out .lake/sqlite-leaf-dasl
```

The output directory contains `inventory.json`, `candidate.json`,
`0.dasl` through `3.dasl` in profile order, and the generated Lean
certificate. After strict elaboration and LeanChecker replay, the
driver writes `coverage.json` with each logical ID, symbol, signature,
ABI, frame, exact slice receipt, and any producer reason. It includes
the record digests and category totals. The three vendored artifacts
can be checked on a host without the ET_REL compiler using
`--linked-only`. An existing object can be supplied with
`--et-rel PATH` and must pass the same pin.

Replay the retained proposal and wire bytes without running the proposer:

```sh
python3 -IB tools/sqlite-leaf-bundle/dasl.py \
  --candidate .lake/sqlite-leaf-dasl/candidate.json \
  --wires .lake/sqlite-leaf-dasl \
  --out .lake/sqlite-leaf-dasl-replayed
cmp .lake/sqlite-leaf-dasl/coverage.json .lake/sqlite-leaf-dasl-replayed/coverage.json
```

## Bindings and scope

The independent host reader checks the exact pins from
[`profile.json`](../../tools/sqlite-leaf-bundle/profile.json), reads each
artifact's static symbol table and checks symbol identity, extent, file
mapping, executable flags and relocation restrictions. A changed file is
rejected even if the admitted code slices are unchanged. The generated Lean
certificate checks exact receipt equality and body correspondence against
this inventory. The consumer selects required DASL rows using the pinned
profile's expected coverage and binds their declarations to these same
independent slices. A producer cannot remove a required row by abstaining
or changing its declaration.

The artifact SHA-256, model and per-artifact scope go in the wire header.
The row ID is the typed bundle's logical ID, and the target reference is
`<logical-id>/body/v1` in that artifact's typed catalog. Source bytes are
inline. V1 uses `pure` with `register-straight/v1`,
`register-acyclic/v1`, `register-framed/v1` or `register-spilled/v1` for the
register layouts. It uses `buffer` with `buffer-recipe/v1` or
`buffer-spilled/v1` for the read and write bodies. A framed row's effect is
`eax-flags-saved-rbp-ret-slot/v1`, and it adds the `writable-frame-slot`
assumption. A spilled register row's effect is `eax-flags-frame-ret-slot/v1`.
A spilled buffer row's effect is `read4-frame-ret-slot/v1` or
`write4-frame-ret-slot/v1`. Both spilled layouts add the `writable-frame`
assumption. A buffer entry's layout must match its body's form.
In ET_REL, the address field holds the symbol's
section-relative value and the source profile says so. The defining ELF
section and relocation flag remain in the full typed receipt checked by
Lean. The v1 witness and assumption IDs are stable labels. Syntactic
acceptance depends on the independently matched declaration and checked
IR body.

DASL acceptance covers the required translated rows. The `-O0` wire has
an empty accepted scope, and all four present symbols stay visible in
the report. The two `-O2` missing rows are independently observed to
lack a defined `STT_FUNC` with the requested name in the admitted static
table. The four `-O0` unsupported rows are present and record the
producer's abstention. The regression also runs the two existing buffer
recipe checks on those exact `-O0` bytes and observes rejection. It
also decodes the two register prologues to `push rbp` independently. Coverage
makes no claim about equivalent code elsewhere in an artifact or about
a larger IR's ability to translate a residual body.

## Kernel and runtime obligations

The host binds the actual ELF file, SHA-256, symbol table and mapped file
slices to the supplied inventory. In Lean, `Bundle.check_sound` proves
the typed module relation relative to that inventory. The certificate
proves exact canonical encoding of the saved bytes, their decode, and
`checkWire` acceptance against independently selected declarations. The
regression rejects changed coordinates and source bytes, a different
artifact, a changed defining section, duplicate builds and wire rows,
an omitted required row, a present row marked missing, a downgraded
accepted row, and a tampered buffer IR with the original wire.

A separate `dasl_replay` proof derives `BodyRuntime` for the required
resolved rows relative to the admitted catalog. First return still
requires the appropriate mapped entry, backed return slot and stack
conditions. Buffer calls also require their read or write permissions
and, for a store, disjointness from live code and the return slot.
ET_REL execution needs a runtime section placement and final mapped
bytes. A `SoundOn` example places the replayed `-Og`
`sqlite.threadsafe` row in a first-return ceiling using the same
conditional contract. This scope relation concerns that row and
adds no linking or whole-artifact semantic claim.
