# Frozen Silmaril wire-compatibility vectors

`wiki-vectors` replays DRISL record vectors written by Silmaril's own Lean encoders through
Covalence's `covalence-lib-dasl` and `covalence-lib-cid`. A vector
is DRISL bytes plus the BLAKE3/DRISL CID Silmaril printed for them. This is conformance evidence
for these samples, not a proof that the two codecs agree on every value.

- `data/hydrogen.json`: 25 records from the pinned Hydrogen tests (`ObjectCodecTest`,
  `LexiconsTest`, `JsonTest`, `Ground/CodecTest`) with Silmaril's Lexicon and schema-reader
  verdicts. Emitted by `lean/HydrogenVectors.lean`.
- `data/depth.json`: the depth bound below, its 126/127 boundary vectors and the out-of-profile
  records. Emitted by `lean/DepthVectors.lean`.
- `data/negative.json`: 9 mechanical mutations of two Hydrogen records (`generate.py --derive`).

`lean/generate.py SILMARIL_REPO BUILD_DIR` regenerates all three from caller-supplied historical sources and `WIKI_VECTOR_SOURCE_REV` with the
pinned toolchain (`leanprover/lean4:nightly-2026-10-30`) and Mathlib closure; `--depth` regenerates
only `depth.json`. `lean/successor/run.sh` builds the G-prover-3 successor fixture.

The JSON fixtures and self-edit replay are frozen compatibility inputs. The historical
source projects under `lean/` document their derivation. The normal test suite replays
the recorded bytes and does not rebuild those projects. The record CIDs authenticate
the DRISL bytes, with provenance metadata outside the hashed records.

## Bounded DASL profile: at most 126 nested containers

P10's interoperable writers and readers accept at most **126** nested lists and maps (a scalar has
depth 0, `[]` has depth 1). This is the deliberate decoder depth bound of P10's bounded DASL
profile, and equals
`covalence_lib_dasl::MAX_DEPTH` (`PROFILE_MAX_DEPTH` in this crate, checked equal at compile
time). Deeper blocks are out of profile: covalence-lib-dasl rejects them with `TooDeep` on decode
and on encode. The hosted decoder cap is not raised. Silmaril's Hydrogen codecs, which have no
depth limit, are not changed: they still write and read deeper blocks (the 127 vectors below are
their output), so such blocks are Hydrogen-only and never interoperable P10 records.

- Boundary vectors (`depth.json`, written by Silmaril's `Block.encode` with Silmaril's BLAKE3 CID,
  and read back by Silmaril's `Block.decode?`): `[[…[0]…]]` and `{"": … {} …}` at depths 126 and
  127. Rust decodes and encodes both 126 vectors byte-identically with the recorded CID, and
  rejects both 127 vectors with `TooDeep` on decode and on encode of the same value.
- `ObjectCodecTest.deep` (70,836 bytes, 603 nested containers) is out of profile and a **required
  `TooDeep` negative**: its raw bytes must hash to the recorded CID, the depth scan must find 603,
  and decoding must return `TooDeep`. The test fails if the record is missing, unlisted, decodes,
  or its CID does not match. Any Hydrogen record deeper than 126 that `depth.json` does not list
  fails the test.

## Verification

| Command | Exit | Key output |
| --- | --- | --- |
| `python3 -I lean/generate.py --depth SILMARIL_REPO BUILD_DIR` | 0 | `depth.json` from the Lean side: 4 boundary vectors (lists and maps, 126 and 127, all read back by Silmaril) and `ObjectCodecTest.deep` measured at 603 containers with the CID recorded in `hydrogen.json`. Lake built 2352 jobs from source (no Mathlib cache) |
| `cargo test --locked -p wiki-vectors` | 0 | 5/5. Of 25 Hydrogen records, 24 round-trip (decode, byte-identical re-encode, Silmaril's CID): 19 positive records and 5 codec-valid schema negatives (each fails the ported Lexicon validator for Silmaril's reason). 1 required `TooDeep` negative (`ObjectCodecTest.deep`, raw CID checked). 9 derived negatives fail with typed errors. Boundary: 126 accepted, 127 rejected (lists and maps, decode and encode) |
