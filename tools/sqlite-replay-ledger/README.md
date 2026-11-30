# SQLite strict replay ledger

The baseline is [44cd86269f54efd2f34fc014b0ca02d03bee5c31][baseline].
The replay verifies the baseline fixture inputs against that Git tree,
independently extracts the selected ELF symbols, runs the existing kernel
checks, and compares each profile's receipts with [expected.json](expected.json).
The ledger includes case-by-case proof references, domains, frames, source
assumptions and host provenance. A profile has an explicit denominator
selected by its originating replay. The full #5510 census remains available
for the rest of the symbol table.

## Baseline accounting

| Evidence | Distinct SQLite names | Exact entries | Byte-distinct symbol bodies | Normalized instruction streams |
| --- | ---: | ---: | ---: | ---: |
| Linked ELF, including the guarded varint callers | 40 | 323 | 21 | 20 |
| Linked ELF with the two varint callers omitted | 39 | 321 | 19 | 19 |
| ET_REL section-bound execution | 5 | 5 | 5 | 5 |
| Dependent varint reader windows | 1 dependency | 2 | 1 window | — |

The reported audit inventory of **330** is reproduced by combining 323
linked entries, five ET_REL entries and two dependent reader windows.
The linked count includes `btreeParseCellPtrNoPayload` once as a name
and twice as an exact symbol entry. The reader windows start at
`sqlite3GetVarint` and cover 56 bytes of each 274-byte symbol. The kernel
also checks equality of the full readers, which is byte evidence. Execution
is proved only along the canonical one-byte path through the caller and
reader, with the private CALL slot and the 24-byte writable `CellInfo`
disjoint from the input, outer return word and live code.
[Corpus contract][varint] · [Matrix replay #6037][matrix-varint]

- The #5510 corpus/matrix replays contribute 312 register extents and
  two guarded errno CFG extents. The older 311-row guide predates the
  kernel-admitted `validJulianDay` symbol at diagnostic GCC VA `0xdde0`.
  The linked diagnostic row has a register-IR execution certificate.
  The section-bound Julian-day proof supplies the higher-level signed
  i64 predicate on the separately pinned ET_REL artifact.
- #5734/#5801 supply six linked DASL acceptances. Four new entries are
  from `gcc-Og`. The two `gcc-O2` entries already occur in the census.
  The typed bundle supplies four additional ET_REL receipts, and the
  retained Julian-day object supplies the fifth. These five bodies
  repeat linked bytes under different artifact and placement evidence.
- The old native compiler pairs contribute three new linked entries.
  The GCC length entry and both legacy Clang entries are new to the
  census join. The GCC version getter already has a census certificate.
  The two varint caller entries complete the 323. [Native compiler manifest][native]
- Name totals use explicit source-name associations for the two compiler
  clones, `nolockLock.constprop.0` and
  `sqlite3NoopDestructor.constprop.0`. The linked entries retain 42
  literal symbol spellings. Same-extent symbols, when present, retain
  their own static symbol indices. Equal bytes across rows point to one
  body digest. The host GNU disassembly projection drops decoded NOPs
  and expresses local targets by instruction ordinal and the admitted
  varint call by callee name. It retains mnemonics, operands and order.
  This projection compares instruction streams; the kernel uses the
  exact bytes.

### Cross-build inspection

| Pair | Verified evidence | Instruction comparison |
| --- | --- | --- |
| `sqlite3_str_length`, legacy GCC `0x10060` and Clang `0x12e70` | Whole-image SHA-256, exact executable symbol spans, and both extracted slices equal the inputs of `strLength_pair`. GCC also has `GccStrLengthFile.CFG.symbol_code_at`. | GCC zeroes EAX before TEST/JE and uses a common RET. Clang branches to a separate zero-return block. |
| `sqlite3_setlk_timeout`, matrix GCC `0x286a0` and Clang `0x242e0` | #6328 checks both exact receipts against one canonical expression. #6364 connects the two accepted receipts to the generated typed C contract through `SqliteSourceSpec.Timeout.canonical_agrees` and `AgreesOn`. Both contributions share the same ledger pair and add zero receipts to the baseline. [Typed C contract][timeout-source] | GCC compares first and uses MOV into EDX for zero. Clang zeroes ECX with XOR before its comparison. Both return the same canonical signed-i32 result. |
| `btreeParseCellPtrNoPayload`, corpus and matrix GCC | Two checked full caller extents share the private address-parameterized first-return proof with the one-byte guard. | Only the rel32 CALL immediate changes. The two normalized streams coincide. |
| `sqlite3_libversion_number`, legacy GCC and Clang | `libversionNumber_pair` applies the same first-return theorem at each executable slice. | The six bytes are identical. |

The length pair assumes SysV entry states and matching nullness. For
non-null entries, each state must admit a four-byte read at its own
`RDI + 24` with the same value. Each execution preserves its own memory.
The C layout and source digest identify the interface; the proof starts from
loaded machine bytes. For timeout, the second integer argument is low RSI,
both SETLK_TIMEOUT and API_ARMOR are disabled, and a valid modeled SysV
return slot is required. The typed C signature is `int (sqlite3 *, int, int)`.
`returns_with_source` supplies an initialized `db` as a C value, interprets
low RSI and RDX as `ms` and `flags`, and retains the canonical first-return
frame. The host replay checks both C preprocessing profiles and ELF
receipts. [Source composition][timeout-source] · [#6364 hosted CI][timeout-ci]

The #5718 source-to-IR rung, #5824 symbolic path proof and #5815 abstract
call-evidence proof have dedicated theorem references. #6335 contributes
generated C contracts, including `sqlite3AbsInt32`. #6337 contributes
abstract WAL recovery and native-data fixtures.

The merged batches are explicit additions. The #5510 baseline
rows retain their original checker outcome.

| Addition | Names | Exact linked entries | Byte-distinct bodies | Pairs with different meaningful streams |
| --- | ---: | ---: | ---: | ---: |
| Batch A | 4 | 8 | 4 | 0 |
| Batch B | 3 | 6 | 6 | 3 |
| Batch C | 5 | 10 | 9 | 0 |
| Batch D | 7 | 14 | 7 | 0 |

Batch A uses byte-identical compiler variants for `walNextHash`, `walHash`,
`pwr10to2` and `pwr2to10`. Its source domain retains the positive page
assertion and the signed overflow bounds. Batch B covers signed saturating
`sqlite3AbsInt32`, guarded ASCII `sqlite3HexToInt` and unsigned
`walFramePage`. The updated Batch B adapter replays #6423. For each
function, two exact image validations compose through `Correct.of_eval`
with a shared downstream theorem (`absEval_sound`, `hexEval_sound` or
`walEval_sound`). The original six entries retain their retirement bounds
and modeled frames. The `jsonHexToInt` alias shares the GCC extent
and has the same bytes at a separate Clang extent, with zero coverage
from either occurrence. [Batch A][batch-a] · [Batch B][batch-b] · [Shared Batch B proofs][batch-b-refinement]

Batch C covers five getter pairs across the stock matrix and diagnostic
builds. The ledger retains each ELF entry address, body and any required
image data. The normalized streams ignore padding,
branch distances and RIP-relative displacements, so these pairs add no
credit for reuse across different streams. The version getter requires the
locally resolved GOT slot and readable pinned string. [Batch C][batch-c]

Batch D adds seven stock 3.54.1 getter pairs. The GCC and Clang bodies
are byte-identical within each pair and give seven normalized streams.
The ledger independently checks the fourteen exact ELF extents against
the batch's kernel-replayed records. It records each read plan, field spec,
read bound and ordered access trace. `sqlite3_context_db_handle` and
`sqlite3_user_data` use the first loaded pointer as the base of the second
read. All seven use the backed SysV return slot and preserve modeled
memory. The source interface assumes the pinned layout and live objects.
[Batch D][batch-d] · [Landed proof batch][batch-d-pr]

The baseline and Batches A through D together cover 59 linked names,
361 exact linked entries and 47 byte-distinct linked bodies.

## Replay

Use the repository's Lean toolchain and the exact Debian compiler environment
from [Dockerfile](Dockerfile). For a fresh local run:

```sh
git fetch origin 44cd86269f54efd2f34fc014b0ca02d03bee5c31 \
  a29561a4a16ee37a98e569412a4b8ede52e47793 \
  eb2bdd32721c2aa9e96e0245ab3a934c438da2ed
scratch=$(mktemp -d)
bash tools/sqlite-replay-ledger/legacy-clang.sh "$scratch/legacy"
python3 -B tools/sqlite-replay-ledger/replay.py \
  --matrix "$scratch/build" --legacy-clang "$scratch/legacy/libsqlite3-clang-19.so" \
  --out "$scratch/replay"
```

The driver calls `sqlite-pure-fixture/replay.py --llvm llvm-objdump-19`.
Pass `--reuse-builds` when using an existing matrix directory. It always
rechecks the whole artifacts and generates a fresh census. The output
directory must be new. The changed-byte regression flips a byte inside the
GCC timeout extent, and the changed-profile regression substitutes the
valid Clang ELF for the pinned GCC profile. Both must be rejected. The
DASL fixture additionally exercises changed receipt data and existing
kernel rejections.

`ledger.json` is written after all selected checks pass. The output also
contains `census/targets.json`, the full census, `pure/census-summary.json`,
`pure/cfg-census-summary.json`, `dasl/coverage.json`, the four `dasl/*.dasl`
records, `julian-day/receipt.json`, and the generated certificate sources.
`batches/canonical/CanonicalTimeoutReceipts.lean` binds the #6328 fixtures
during the #6364 source replay. `batches/batch-b/Audit.lean` checks the
separate image validations and the shared result proofs. Batch C retains
its re-extracted `batches/batch-c/checked-records.json` and normalized
`batches/batch-c/streams.json`. Batch D retains
`batches/batch-d/checked-records.json` and `batches/batch-d/axioms.txt`,
including its changed-byte, read-bound and dependent-span checks.
The [hosted replay workflow][ci] publishes the ledger, logs and selected
adapter artifacts.

## Batch handoff

Supply the existing replay command, proof module and declaration, the
artifact ID and whole-file SHA-256, and each symbol's name, table index,
address, file offset, size and exact body hash. Include ABI and declared
argument interpretation, runtime domain and frame, source/interface
premises, and the host/kernel boundary. State where names are aliases or
specializations. For a claimed new cross-build reuse, identify the common
downstream theorem and the two meaningful streams. A common specification
without exact replays belongs with source or abstract evidence. Tests may
support an adapter's inspection; they supply no kernel receipt.

Add merged handoffs through explicit adapters and report them as batch
evidence. The baseline fixture inputs, rows and digests stay tied to the
audit revision.

[baseline]: https://github.com/hiloopai/silmaril-lean/tree/44cd86269f54efd2f34fc014b0ca02d03bee5c31
[varint]: ../../docs/projects/sqlite-varint-elf.md
[matrix-varint]: ../../docs/projects/sqlite-varint-matrix-reuse.md
[native]: ../../corpus/sqlite/equivalence/native-compilers/manifest.json
[ci]: ../../.github/workflows/sqlite-replay-ledger.yml
[batch-a]: ../sqlite-pure-batch-a/README.md
[batch-b]: ../sqlite-pure-batch-b/README.md
[batch-b-refinement]: https://github.com/hiloopai/silmaril-lean/pull/6423
[batch-c]: ../sqlite-getters-batch-c/README.md
[batch-d]: ../sqlite-getters-batch-d/README.md
[batch-d-pr]: https://github.com/hiloopai/silmaril-lean/pull/6444
[timeout-source]: ../../docs/projects/sqlite-source-specs.md#canonical-timeout-across-gcc-and-clang
[timeout-ci]: https://github.com/hiloopai/silmaril-lean/actions/runs/46458623186/attempts/2
