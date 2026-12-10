# Checked abstract-CAS DASL-bag-to-execution seam for pinned SQLite artifacts

This seam connects root-pinned abstract-name CAS stores (`CasStore Name`) — and
concrete BDASL BLAKE3 wire stores (`casOfBdasl` over `BdaslFixture.lean`) —
directly to the repository's existing ELF, x86-64, IR, and
`Semantics.FunctionBag` execution proofs.

- **Definitions:** [`Silmaril/Elf/Corpus/SqliteDaslBag/Seam/Defs.lean`](../../../Silmaril/Elf/Corpus/SqliteDaslBag/Seam/Defs.lean)
- **Theorems:** [`Silmaril/Elf/Corpus/SqliteDaslBag/Seam/Thms.lean`](../../../Silmaril/Elf/Corpus/SqliteDaslBag/Seam/Thms.lean)
- **Proofs:** [`Silmaril/Proofs/Elf/Corpus/SqliteDaslBag/Seam.lean`](../../../Silmaril/Proofs/Elf/Corpus/SqliteDaslBag/Seam.lean)
- **Single-source-of-truth BDASL BLAKE3 fixture:** [`Silmaril/Elf/Corpus/SqliteDaslBag/BdaslFixture.lean`](../../../Silmaril/Elf/Corpus/SqliteDaslBag/BdaslFixture.lean)
- **Positive replays & fail-closed negative checks:** [`Silmaril/Elf/Corpus/SqliteDaslBag/Seam/Checks.lean`](../../../Silmaril/Elf/Corpus/SqliteDaslBag/Seam/Checks.lean)
- **External BDASL BLAKE3 authenticator & CI test:** [`scripts/check-dasl-function-bag.py`](../../../scripts/check-dasl-function-bag.py) · [`scripts/test_dasl_function_bag.py`](../../../scripts/test_dasl_function_bag.py)

## Architecture: abstract-name CAS in Lean + external BDASL BLAKE3 check

Lean's core seam performs **no SHA-256 or BLAKE3 hashing** and makes **no
hash-injectivity or collision-freedom assumption**:

1. **Abstract `CasStore Name` inside Lean:** every seam checker and theorem is
   polymorphic over `{Name : Type}` and takes a functional `store : CasStore Name`
   together with a **caller-pinned `root : Name`**. `casStore_toDaslStore_binding`
   guarantees functional, consistent `name ↦ Shallow Name` and `name ↦ ByteArray`
   bindings in `Dasl.Store Name`.
2. **Thin typed BDASL wire boundary (`casOfBdasl`):** adapts raw bytes and
   `Wire.BdaslCid` names into `CasStore Wire.BdaslCid`, enforcing canonical
   DRISL CBOR parsing and strict object (`0x71`) vs raw-blob (`0x55`) codec
   disjointness (`casOfBdasl_disjoint_domains`, `casOfBdasl_readObj_raw_invalid`,
   `casOfBdasl_readBlob_obj_invalid`).
3. **External BLAKE3 authentication (trusted handoff):**
   `scripts/check-dasl-function-bag.py` (automatically run in CI via
   `scripts/test_dasl_function_bag.py` under `helpers / helpers`) parses
   `BdaslFixture.lean` directly — the exact same bytes and CIDs that Lean checks
   — and authenticates the caller-pinned root CID, every reachable member object
   CID, and any consumed residual raw-blob CID using the repository's real
   BLAKE3 reference (`scripts/blake3-layout/reference.py`). Claiming
   cryptographic BDASL authentication requires running this external checker;
   exact-digest checking is not a collision-resistance proof.

## Reusable checked seam primitives

| Primitive | Soundness theorem | What it enforces |
| --- | --- | --- |
| `resolveBagRoot` | `resolveBagRoot_sound` | Caller-pinned `root : Name` resolves in `store.toDaslStore.objects` to a `WF` `BagManifest Name` (`toShape.Valid`), every member resolves in `store.toDaslStore.objects`, and every residual raw blob resolves in `store.toDaslStore.blobs`. |
| `checkStrictPairedMember` | `checkStrictPairedMember_sound` | Exact `FuncType` (ABI/registers/effects), `.paired .x86_64` with `hasRelocations = false`, exact machine bytes, and `.strict` IR decoding (`decodeIr .strict`). Ignores `ClaimRef` strings completely. |
| `checkOpaqueCaller` | `checkOpaqueCaller_sound` | Partial-cut caller resolved with expected `FuncType` and explicit `silmaril/ir/opaque/v1` payload (never admitted as behavioral evidence). |
| `checkOpenImport` | `checkOpenImport_sound` | Unresolved import remains explicitly present in `manifest.imports` and no wire in `manifest.wires` originates at its `(caller, site)`. |
| `checkAmbientExport` | `checkAmbientExport_sound` | Named ambient export (`fromSite = none`) matches target ID, symbol, and `FuncType`. |

## Proved composed theorems

### 1. Linked caller/callee cut: `computeYMD -> validJulianDay` (`julianDay_dasl_cut_exec_sound`)

Polymorphic in `{Name : Type} {store : CasStore Name} {root : Name}`. Given
`checkJulianDayCutRoot store root = .ok witness`, ET_REL binding
`SqliteJulianDay.Bag.Call.Bound raw`, machine entry
`SqliteJulianDay.Bag.Call.Ready raw pre`, and any `tailEffects`, derives:

1. `store.toDaslStore.Binding`, root binding at caller-pinned `root`,
   `witness.manifest.WF`, and `witness.manifest.toShape.Valid`.
2. Resolved `validJulianDay` (paired 20-byte machine code, `hasRelocations = false`,
   `sysvI64ToI32Pure`, strict acyclic `validJulianDayCfg`) and resolved
   `computeYMD` (explicitly `.opaque`, never admitted as behavioral evidence).
3. Exact internal call wire agreement with `Call.link.flatten` and open
   preservation of unresolved `"computeYMD+0x12b:datetimeError"` (no wire at
   `(computeYMDId, 0x12b)`).
4. Linked native x86 and register-IR runs (`Step.Within w.flatten`), exact
   `[store slot, load slot]` trace, RIP/RSP restoration, confined 8-byte write
   `Memory.WritesOnly pre.memory final.memory slot 8`, and exact return-value
   equality between native `eax` and pure evaluation of the **resolved** DASL
   `ScalarCfg`.

Instantiated on BOTH abstract `Nat` names (`Checks.nat_julianDay_cut_end_to_end`)
and the shared BDASL BLAKE3 fixture (`Checks.bdasl_julianDay_cut_end_to_end`).

### 2. Strict loader-to-execution leaf pair: `sqlite3_threadsafe` + `sqlite3Get4byte` (`ogLeafPair_dasl_exeLoaded_sound`)

Polymorphic in `{Name : Type} {store : CasStore Name} {root : Name}`. Given
`checkOgLeafPairRoot store root = .ok witness` (**100% `.strict` IR**, zero
opaque bodies admitted) and `Dyn.ExeLoaded (Og.file :: fs) (0#64 :: bs) ifn false res m.memory`,
derives root/member bindings in `store.toDaslStore`, `FirstReturn` /
`Open9.Reaches` / silent `CLI.X86Linux` + projected `PureLeaf.Canonical.Expr`
equality for `sqlite3_threadsafe`, and `BufferLeaf.Effect .get4` +
`BufferLeaf.IR.Implements` for `sqlite3Get4byte`.

Instantiated on BOTH abstract `Nat` names (`Checks.nat_ogLeafPair_end_to_end`)
and the shared BDASL BLAKE3 fixture (`Checks.bdasl_ogLeafPair_end_to_end`).

## Explicit assumptions, scope, and non-claims

- **External BLAKE3 authentication:** Lean checks abstract-CAS binding,
  canonical BDASL wire parsing, disjoint `0x71`/`0x55` codecs, schema/ABI/IR
  agreement, and conditional execution. Cryptographic BDASL BLAKE3 name
  authentication is performed externally by `scripts/check-dasl-function-bag.py`
  / `scripts/test_dasl_function_bag.py` over the exact same `BdaslFixture.lean`
  bytes. Neither Lean nor the external checker asserts collision freedom.
- **No opaque behavioral admission:** `computeYMD` is opaque outside the
  relocated `+0x1d` PC32 call window justified by `Call.Bound raw`.
- **Environmental premises stay explicit:** `Call.Bound raw` + `Call.Ready raw pre`
  for `julianDay_dasl_cut_exec_sound`; zero-bias non-lazy `Dyn.ExeLoaded` +
  `CallReady` / `BufferLeaf.Entry` for `ogLeafPair_dasl_exeLoaded_sound`.
- **Untrusted claims:** `ClaimRef` strings are never trusted as proofs.
- **Not whole-SQLite verification:** covers the pinned SQLite 3.54.1 leaves and
  the single `+0x1d` call cut only.

## Fail-closed test coverage

- **In Lean (`Seam.Checks` & `FunctionBag.Examples`):** wrong body bytes with
  forged `ClaimRef`, wrong ABI/memory effect, opaque body smuggling, unexpected
  relocations, mismatched strict IR, dropped or closed `datetimeError` open
  import, cross-bag mismatch, wrong/missing pinned root, missing member,
  raw-as-object (`0x55` at root/member), object-as-raw (`0x71` at residual blob),
  malformed CBOR, foreign schema, and SHA-256-only DASL rejection of BLAKE3 CIDs.
- **Externally in Python (`scripts/test_dasl_function_bag.py`, CI `helpers`):**
  wrong caller-pinned root, missing member, tampered member bytes/digest,
  SHA-256 (`0x12`) multihash rejected where BLAKE3 (`0x1e`) required,
  raw-as-object and object-as-raw codec confusion, noncanonical/malformed CBOR,
  foreign schema, opaque rejection under strict policy, and stale/modified
  `BdaslFixture.lean` handoff detection.

## Scaling roadmap (next 3 increments)

1. **Batch already-checked SQLite leaves through `checkStrictPairedMember`:**
   instantiate `MemberSpec` + `checkStrictPairedMember_sound` over the remaining
   leaves in `Silmaril.Elf.LeafBundle.Dasl` (`sqlite3Put4byte`,
   `sqlite3_setlk_timeout` acyclic CFG, ET_REL leaves).
2. **Discharge a second call edge:** compose `checkOpenImport` and
   `checkStrictPairedMember` over `SqliteOneByteVarint`
   (`sqlite3BtreeParseCellNoPayload` → `sqlite3GetVarint32`) or `LinkWitness` +
   `Validation.lift`, keeping remaining external calls explicitly open.
3. **Cross one effectful VDBE or pager/VFS boundary:** bind a `MemoryEffect.readWrite`
   caller from `Silmaril.Machine.SqliteVfs.FileView` (`TableLeaf` / `VdbeLeaf`)
   with explicit `MemEvent` footprint summaries over checked pure/buffer helpers.
