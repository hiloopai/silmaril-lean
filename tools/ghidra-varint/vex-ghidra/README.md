# Bidirectional Valgrind VEX ↔ Ghidra P-code Bridge (SQLite x86-64 Varints)

Verified AST-to-AST translation, round-trip simulation, structural checks, and isolated Sail-x86-64 oracle overlays for the pinned benign SQLite x86-64 varint fixtures:

- `sqlite3VarintLen` (33 bytes): [`tools/ghidra-varint/length.hex`](../length.hex)
- `sqlite3PutVarint` / `sqlite3GetVarint` / helper (784 bytes): [`tools/ghidra-varint/codec/codec.hex`](../codec/codec.hex)

## Public Verified Surface

Audit the public theorem boundary in [`Silmaril/Machine/Ghidra/Varint/VexGhidra/Thms.lean`](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/Thms.lean) and public definitions in [`Silmaril/Machine/Ghidra/Varint/VexGhidra/Defs.lean`](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/Defs.lean).

| Artifact / Entry | Directions Proved | Public Theorems |
| --- | --- | --- |
| `sqlite3VarintLen` (entry PC `0`, all `UInt64`, opaque caller `σ`) | Raw VEX (5 blocks), Raw Ghidra (10 instrs), `G → V` (10 blocks), `V → G` (5 packets / 5 instrs), `V → G → V` (5 blocks, exact `IMark`s), `G → V → G` (10 packets / 10 instrs, exact `IMark`s) | `length_checked_all_six_agree`, `length_vexToGhidra_checked_preserves_ok`, `length_ghidraToVex_checked_iff`, `length_packetsToVex_checked_preserves_ok`, `length_packetsToVex_checked_reflects_ok` |
| `sqlite3PutVarint` / `sqlite3GetVarint` short paths (`put`: `x < 16384`; `get`: 1-byte / 2-byte `Short.shortInput`) | Raw Ghidra `Codec.code` (194 instrs), Real short VEX (9 blocks), `G → V` (194 blocks), `V → G` (9 packets / 13 instrs), `V → G → V` (9 blocks, exact `IMark`s), `G → V → G` (194 packets, exact `IMark`s) | `codec_checked_short_all_six_agree`, `codec_vexToGhidra_checked_preserves_ok`, `codec_ghidraToVex_checked_iff`, `codec_packetsToVex_checked_preserves_ok`, `codec_packetsToVex_checked_reflects_ok` |
| Full `Codec.code` (all 194 instrs, all 3 entries `put`, `helper`, `get`) | `G → V` (preservation + reflection), `G → V → G` (source-success preservation + exact single-instruction `IMark`s) | `codec_full_ghidraToVex_checked_iff`, `codec_full_roundTrip_GVG_preserves_ok` |
| Multi-call Monotonicity / Refinement / Composition (`#10174`) | All 5 concrete bridge machines (`VexRaw`, `G → V`, `V → G`, `V → G → V`, `G → V → G`) over `SucceededOn` programs, `Monotonicity.mix w x`, and strict refinement witnesses on inhabited `mixReady` | `mixReady_inhabited`, `bridge_monotonicity_refinement_and_mix` |

### Core Modules & Proof Architecture

- Operational semantics & checked whole-program translators:
  - [`Silmaril/Machine/Ghidra/Varint/VexGhidra/Vex.lean`](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/Vex.lean)
  - [`Silmaril/Machine/Ghidra/Varint/VexGhidra/Fixture.lean`](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/Fixture.lean)
  - [`Silmaril/Machine/Ghidra/Varint/VexGhidra/TranslateLength.lean`](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/TranslateLength.lean)
  - [`Silmaril/Machine/Ghidra/Varint/VexGhidra/TranslateCodec.lean`](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/TranslateCodec.lean)
- Proofs:
  - Direct fixture executions: `VexBits.lean`, `VexLength.lean`, `VexCodec.lean`
  - `G → V` simulation & reflection: `GhidraToVexCore.lean`, `GhidraToVexLength.lean`, `GhidraToVexCodec.lean`
  - `V → G` simulation & round trips: `VexToGhidraLength.lean`, `VexToGhidraLengthSim.lean`, `VexToGhidraCodec.lean`, `VexToGhidraCodecExpr.lean`, `VexToGhidraCodecSim.lean`, `CodecGvgKernel.lean`, `CodecGvgCheck.lean`
  - Monotonicity & refinement (`#10174`): `BridgeMonotonicity.lean`
  - Kernel-checked negative & regression controls: [`Silmaril/Proofs/Machine/Ghidra/Varint/VexGhidra/Checks.lean`](../../../Silmaril/Proofs/Machine/Ghidra/Varint/VexGhidra/Checks.lean)

## Isolated Sail-x86-64 Oracle Overlays

Both overlays live in standalone Lake packages without modifying core oracle modules or the root Lake configuration:

1. **Length overlay** ([`length-oracle/LengthOracleOverlay.lean`](length-oracle/LengthOracleOverlay.lean), [`length-oracle/Checks.lean`](length-oracle/Checks.lean)) — pinned to `#10169` (`00195814bdfff9f1a8f26ff3f0f8c2b38d97e7a4`, `Silmaril/Machine/Ghidra/Oracle` tree `f29c34213b0854b7ac6687a10fec6d0e880af420`):
   - Exact 33-byte code binding (`AdmitsLengthBridge`), six-way Sail agreement (`sail_oracle_all_six_agree`), behavioral equivalence (`sail_same_behaviors_all`), and domain monotonicity (`sail_translation_mono_roundtrips`).
   - Single-byte opcode mutations (bytes 1, 32) and immediate mutations (bytes 3, 22) rejected with original oracle tables untouched; mutated VEX semantic divergence witness; explicit witness that observation is strictly unsigned 32-bit `EAX` + unchanged caller `mem` (flags/RSP/RIP are outside the projection).
2. **Short-codec overlay** ([`codec-oracle/CodecOracleOverlay.lean`](codec-oracle/CodecOracleOverlay.lean), [`codec-oracle/Checks.lean`](codec-oracle/Checks.lean)) — pinned to `#10193` (`f006cef5449e872c28e5f3961374860f52446f61`, `Silmaril/Machine/Ghidra/Varint/CodecOracle` tree `15ebfe0345cc074d04994a3feabeb5bc86570edc`):
   - Exact 784-byte code binding (`AdmitsCodecBridge`), six-way Sail agreement on every backed short `put` (`x < 16384`) and 1-/2-byte `get` including noncanonical `0x80 0x00` (`sail_codec_all_six_agree`), multi-call `runs` equivalence (`sail_codec_runs_iff_all`), refinement order on inhabited `CodecOracle.ready` (`sail_codec_short_order_roundtrips`), `put x; get` round trip (`sail_codec_put_get_roundtrip`), and strict refinement witness (`sail_codec_strict_pair_roundtrips`).
   - Single-byte opcode mutations (bytes 193, 274), immediate mutations (bytes 195, 280), and unused tail-byte mutation (byte 783) rejected with original snapshot/tables untouched; mutated VEX semantic divergence witness; explicit witness that non-short `put 16384` lies outside both `CodecOracle` and the 9-block short VEX codec.

## External Structural Checks (PyVEX / C LibVEX)

- [`export_vex.py`](export_vex.py): reproduces [`Fixture.lean`](../../../Silmaril/Machine/Ghidra/Varint/VexGhidra/Fixture.lean) from pinned `pyvex` (`requirements.txt`) and verifies byte-for-byte identity (`--check`).
- [`validate_pyvex.py`](validate_pyvex.py): parses all **218 emitted VEX blocks** (`ghidraLenVex` 10, `lenVgv` 5, `ghidraCodecVex` 194, `codecVgv` 9) into PyVEX `IRSB` objects, runs `IRSB.typecheck()` and C LibVEX `sanityCheckIRSB(..., require_flatness=1, Ity_I64)`, and runs 3 PyVEX negative controls.
- **Important**: PyVEX `IRSB.typecheck()` and C LibVEX `sanityCheckIRSB` are **structural well-formedness checks only — NOT semantic certificates**. Semantic soundness comes exclusively from the Lean kernel proofs and Sail oracle overlays.

## Material Limits, Assumptions & Open Gaps

1. **UNCHECKED internal single-block / single-packet helpers**:
   - `vexBlockToGhidraLengthPacket`, `vexBlockToGhidraCodecPacket`, `ghidraLengthInstrToVex`, `ghidraCodecInstrToVex`, `ghidraLengthPacketToVex`, `ghidraCodecPacketToVex`, and `Vex.execBlock` are **UNCHECKED internal helpers**, not standalone validated artifacts.
   - Single-block converters do not enforce whole-program duplicate-entry, overlapping-span, or split-RET internal-PC disjointness (witnessed in `Checks.lean`: single-block converters accept self-target split-RET while checked whole-program converters reject `.targetHitsInternalRet`). Arbitrary starting PCs inside flattened instruction lists can land directly in a split `RET`.
   - `Vex.execBlock` does not reject non-flat expressions or unused invalid `types` (witnessed by `witness_execBlock_is_not_a_validator`) and erases the `RET` stack pop under the caller-return abstraction.
2. **Direction asymmetry (`V → G` source-success preservation, not arbitrary reflection/faults)**:
   - `vexToGhidraLengthPackets` and `vexToGhidraCodecPackets` prove **source-success preservation** at named entries, NOT arbitrary fault reflection or fault equivalence.
   - Whole-program packet conversion (`ghidra*PacketsToVex`) is sound but conservative (not total): e.g., dead `BRANCH`/`RETURN` fallthroughs whose syntactic `pc + size` hits an internal `retMark?` are conservatively rejected (`witness_conservative_dead_branch_fallthrough_rejected`).
3. **Supported LibVEX codec fragment (9 short-codec blocks)**:
   - Only the 9 real LibVEX short-codec blocks (`Fixture.vexCodecShortBlocks`) covering `put` (`x < 16384`) and 1-/2-byte `get` are lifted and verified on the VEX codec source side.
   - Multi-byte helper paths (`x ≥ 16384`, 3..9-byte `get`), lazy-flag operations outside `{COPY, SUBQ, LOGICB, LOGICL, SHRQ}`, dynamic shifts without a statically proved `< width` bound, and blocks whose targets or named entries collide with an internal split-RET mark are unsupported and fail closed.
4. **Packet `IMark` placement vs raw instruction-stream execution**:
   - `LengthBlockPacket` / `CodecBlockPacket` preserve exact variable-length x86 `MarkSpan` lists (`1 ≤ len ≤ 15`, contiguous, `delta = 0`) at block/packet boundaries rather than interleaving per-instruction `IMark`s between lowered p-code operations inside arbitrary raw instruction streams.
5. **External oracle extraction boundary**:
   - The Sail-to-table / Sail-to-snapshot extraction boundary remains that documented in `tools/ghidra-varint/oracle/TRUST.md` and `tools/ghidra-varint/codec-oracle/README.md`.
   - Length Sail projection equates unsigned 32-bit `EAX` and unchanged caller RAM only (no flag/RSP/RIP equivalence across models).

## Deterministic Replay

Create an isolated virtualenv with the hash-pinned `pyvex` dependencies in [`requirements.txt`](requirements.txt), then pass its interpreter explicitly via `VEX_PYTHON`:

```bash
python3 -m venv .venv-vex
.venv-vex/bin/pip install --require-hashes -r tools/ghidra-varint/vex-ghidra/requirements.txt
VEX_PYTHON=.venv-vex/bin/python tools/ghidra-varint/vex-ghidra/check.sh
```

If `VEX_PYTHON` is unset, `check.sh` uses `python3` from `PATH` (it never auto-discovers temporary environments). Pass `--skip-pyvex` to run steps 1–6 using Lean only without installing `pyvex`.

Verifies:
1. SHA-256 provenance manifest (`PROVENANCE.sha256`).
2. Zero `sorry`, `admit`, `native_decide`, or custom `axiom` in bridge and overlay sources.
3. `lake -d tools/ghidra-varint build --wfail` on `Thms` and `Checks`.
4. Transitive `Lean.collectAxioms` audit (`[propext, Classical.choice, Quot.sound]` only).
5. Isolated Sail length (`#10169`) and short-codec (`#10193`) oracle overlays (`--wfail` + embedded axiom audits).
6. Independent `leanchecker --fresh` kernel replay on `Thms`, `Checks`, `length-oracle/Checks`, and `codec-oracle/Checks`.
7. `export_vex.py --check` and `validate_pyvex.py` (218 emitted VEX blocks + 3 PyVEX negative controls).
