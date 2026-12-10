# DASL assembly function types, abstract-CAS function bags, and extensible basic IR (v1)

This note specifies the v1 DASL representations for assembly function types,
content-linked function bags over an abstract CAS name type `Name : Type`, and
an extensible basic IR envelope, together with the thin BDASL wire boundary
(`Silmaril.Formats.Dasl.FunctionBag.Wire`) and the external deterministic
BLAKE3 BDASL authenticator (`scripts/check-dasl-function-bag.py`).

## Inventory and dependency boundaries

This development reuses the repository's existing DASL, DRISL, BDASL, and
`Semantics.FunctionBag` foundations with zero cryptographic dependencies in
Lean's function-bag and execution-seam proof stack:

| Layer | Reused modules | Modules | Region / dependency scope |
| --- | --- | --- | --- |
| Canonical AST & abstract CAS | `Silmaril.Formats.Dasl.Defs`, `Encode.Thms`, `Resolve.Defs`, `CallGraph.Defs` | `Silmaril.Formats.Dasl.AsmFuncType.{Defs,Thms}`, `BasicIr.{Defs,Thms}`, `FunctionBag.{Defs,Thms,Examples}` | `Formats` (`Prelude`, `Semantics`, `Numeric`, `Logic`, `Formats` — **no** `Crypto`, `Machine`, `Elf`, `X86`, or `Project`) |
| Thin BDASL wire adapter | `Silmaril.Formats.Dasl.Wire.Profile.Defs` (`Profile.bdasl`, `BdaslCid`), `Wire.Canonical.Thms` (`bdasl_roundtrip`) | `Silmaril.Formats.Dasl.FunctionBag.Wire.{Defs,Thms}` | `Formats` (zero `Crypto` dependency; object `0x71` vs raw `0x55` codec separation) |
| Semantic bag model | `Silmaril.Semantics.FunctionBag.Defs` | `BagManifest.toShape`, `ResolvedBag.toFunctionBag`, `bagManifest_wf_toShape_valid` | `Formats` → `Semantics` |
| SQLite fixtures, BDASL fixture & execution seam | `SqliteAssembly.Checks`, `SqliteBufferLeaves.Defs`, `SqliteTranslationRecord.Defs`, `SqliteJulianDay.Bag.Call.Thms`, `SqliteLeafSeam.Thms` | `Silmaril.Elf.Corpus.SqliteDaslBag.{Defs,Thms,BdaslFixture}`, `Seam.{Defs,Thms,Checks}` | `Elf` (completely isolated from `Formats`, zero SHA-256 / BLAKE3 recomputation) |
| External BDASL BLAKE3 authenticator | `scripts/blake3-layout/reference.py` (official-vector BLAKE3) | `scripts/check-dasl-function-bag.py`, `scripts/test_dasl_function_bag.py` | Pure Python 3; automatically executed by CI `helpers / helpers` |

`Silmaril.X86.Assembly.Block` and the frozen replay ledger
(`tools/sqlite-replay-ledger/first-milestone.json`) are untouched.

## Conceptual boundaries

### 1. Abstract-name CAS in Lean vs external BDASL BLAKE3 authentication

Following the repository's `Silmaril.Wasm.Wac.Dasl` precedent, Lean's core bag
schemas (`IrEnvelope Name`, `FunctionObj Name`, `BagManifest Name`), functional
store (`CasStore Name`), root-pinned resolver (`resolveBagRoot`), and execution
seam (`Seam`) are polymorphic in an **arbitrary abstract `Name : Type`**:

- Inside Lean, `CasStore Name` supplies functional, consistent name↦object
  (`Shallow Name`) and name↦raw-blob (`ByteArray`) lookups with
  `casStore_toDaslStore_binding` (`Store.Binding`), distinguishing `.missing`
  from `.invalidWire` and `.found`. Lean performs **no SHA-256 or BLAKE3
  recomputation** and **never assumes content hashes are injective**.
- At the typed wire boundary (`Silmaril.Formats.Dasl.FunctionBag.Wire`),
  `casOfBdasl` adapts a byte reader through `Wire.Profile.bdasl` (`Wire.BdaslCid`,
  supporting BLAKE3 `0x1e` and SHA-256 `0x12`, with disjoint `0x71` object and
  `0x55` raw-blob codecs: `casOfBdasl_disjoint_domains`,
  `casOfBdasl_readObj_raw_invalid`, `casOfBdasl_readBlob_obj_invalid`).
- Externally, `scripts/check-dasl-function-bag.py` (tested in CI by
  `scripts/test_dasl_function_bag.py`) reads the **exact single-source-of-truth
  fixture** `Silmaril/Elf/Corpus/SqliteDaslBag/BdaslFixture.lean`, verifies
  canonical DRISL CBOR round-trip, and authenticates the **caller-pinned root
  CID**, every reachable member object CID (`0x01 0x71 0x1e 0x20 || blake3(wire)`),
  and any consumed residual raw-blob CID (`0x01 0x55 0x1e 0x20 || blake3(raw)`)
  using `scripts/blake3-layout/reference.py`.
- **Trusted handoff & non-claims:** claiming cryptographic BDASL BLAKE3
  authentication of the names used by Lean requires running the external
  checker on the same `BdaslFixture.lean` bindings (checked byte-for-byte via
  `--check-lean`). Exact-digest checks are deterministic equality checks, not a
  collision-resistance proof.

### 2. ABI signature vs storage bindings vs unchecked annotations

`silmaril/asm-func-type/v1` (`Silmaril.Formats.Dasl.AsmFuncType.FuncType`)
separates:
1. Abstract value signature (`TypeSig`: `i8`/`i16`/`i32`/`i64`/`bool`/`ptr`),
2. Concrete machine ABI binding (`AbiBinding`: `sysv64`, `paramLocs`,
   `returnLocs`, sorted disjoint `clobbered`/`preserved` registers,
   `clobbersFlags`, `memoryEffect`, `stackEffect`),
3. Optional non-checked metadata (`Annotation`, sorted non-empty keys).

### 3. Function objects, bags, and cycles

- `silmaril/asm-function/v1` (`FunctionObj Name`) separates manifest-scoped
  `LogicalId`, `FuncType`, optional `SymbolProvenance`, `ImplBody Name`
  (`machine-bytes` / `ir` / `paired` / `opaque`), untrusted `ClaimRef Name`
  metadata, and `Annotation`s.
- `silmaril/function-bag/v1` (`BagManifest Name`) links members by abstract
  object links (`Link.obj target`) while routing internal call-graph `wires` by
  `LogicalId`, so recursive call sets form cycles in `wires` while the CAS
  object-link graph remains a strictly acyclic depth-1 DAG
  (`depthOne_store_depends_acyclic`, `Examples.natCyclicBag_object_links_acyclic`).

### 4. Version, namespacing, critical-extension, and opaque policy

- Top-level tags: `silmaril/asm-func-type/v1`, `silmaril/ir/v1`,
  `silmaril/asm-function/v1`, `silmaril/function-bag/v1`. Unknown version,
  dialect, calling-convention, register, effect, or op tags are rejected.
- `IrEnvelope Name` carries `payload : Shallow Name`, allowing new dialects to
  plug in via `DialectSpec Name Body` without modifying the common envelope
  (`Examples.toyConstDialect`).
- Unknown `criticalExts` are rejected (`dialect_rejects_unknown_critical`).
  Built-in dialects: `silmaril/ir/scalar-expr/v1` (critical ext `pure-no-mem/v1`)
  and `silmaril/ir/scalar-cfg/v1` (critical ext `acyclic/v1`).
- `silmaril/ir/opaque/v1` is rejected under `DecodePolicy.strict` and admitted
  only under `DecodePolicy.allowOpaque`.

## Pinned SQLite 3.54.1 BDASL BLAKE3 fixtures (`BdaslFixture.lean`)

All six canonical BDASL DRISL wire objects and their real BLAKE3 object CIDs
(`0x01 0x71 0x1e 0x20 || blake3(wire)`) are pinned in
`Silmaril/Elf/Corpus/SqliteDaslBag/BdaslFixture.lean`:

| Fixture object | Size (bytes) | BDASL BLAKE3 CID (`bafyr4i...`) |
| --- | ---: | --- |
| `sqlite3_threadsafe` (`FunctionObj`) | 534 | `bafyr4ia7tdbm4filmlbxeps6dyocvtbm5wfcdhtlbkfbmyu7xb56osi5ny` |
| `sqlite3Get4byte` (`FunctionObj`) | 545 | `bafyr4icaucd54f5xlaq45ue7viscztafvchh6hufwmlnk74vygqclwea3a` |
| `ogLeafPairBag` (`BagManifest` root) | 1076 | `bafyr4iepnqcyxxdujaxkd3mtkpzqeqjamq6kmoznw6err3mxwec3nn56lm` |
| `validJulianDay` (`FunctionObj`) | 545 | `bafyr4ichwsrcbtoot4dqnioln5bnkkrtcfwmrrepzqeq6yuhvqvrzasy7a` |
| `computeYMD` (`FunctionObj`) | 458 | `bafyr4ihqylc75h3kv36medhebbaoyrl7dqnyrc7sunast4eprrucpycf64` |
| `julianDayCallBag` (`BagManifest` root) | 1008 | `bafyr4iergexskx4ujayiuvyhypj7kdiuzwlm5fgaevcb2tpjhz4lrjkkvq` |

## Reproduce checks

```sh
lake build --wfail \
  +Silmaril.Formats.Dasl.AsmFuncType.Thms \
  +Silmaril.Formats.Dasl.BasicIr.Thms \
  +Silmaril.Formats.Dasl.FunctionBag.Thms \
  +Silmaril.Formats.Dasl.FunctionBag.Wire.Thms \
  +Silmaril.Formats.Dasl.FunctionBag.Examples \
  +Silmaril.Elf.Corpus.SqliteDaslBag.Thms \
  +Silmaril.Elf.Corpus.SqliteDaslBag.BdaslFixture \
  +Silmaril.Elf.Corpus.SqliteDaslBag.Seam.Checks

python3 -I scripts/check-dasl-function-bag.py --check-lean
python3 -m unittest discover -s scripts -p 'test_*.py'
```

See [`docs/projects/formats/dasl-bag-execution-seam.md`](dasl-bag-execution-seam.md) for
the composed execution theorems, explicit assumptions, fail-closed checks, and
scaling roadmap.
