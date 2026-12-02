# Kernel conversion checks

`Silmaril.Prelude.Bits.ConversionChecks` checks substantive conversions by
**definitional equality (`rfl`)**. It checks a 4096-byte packed leaf in both
directions under `maxHeartbeats 100`, and a nonuniform 64-byte input through
the standard `List Bool` view under `maxHeartbeats 20000`.
The existing [window checks](README.md) cover arbitrary offsets, cross-leaf
windows, padding, and the pinned 15,960-byte executable.

The optional public header `Silmaril.Prelude.Bits.Checked.Thms` adds:

- `ofKBytes?`: validate byte-tree caches before the existing leaf-preserving conversion.
- `get?`: a `Bool` at a logical bit offset, excluding EOF.
- `read?` and `slice?`: range checks for half-open windows, including width zero at EOF.
- List contracts, nested-window offset addition, and `ofList_toList_leaf` under
  `Packed.Canonical`. Arbitrary trees and leaves with ignored garbage have semantic
  equality laws; the structural inverse requires the canonical-leaf hypothesis.

Only `ofKBytes?` validates source caches. The other checked queries check ranges;
their list-view laws require `wf = true`, as do the underlying operations.
A one-bit true packed read is `0x80`; `get?` observes it as `true`.
No Prelude module imports Formats; `KBits.Bit` and `Formats.Compression.Bit`
are both aliases for `Bool`.

## Reproduce the conversion sweep

From the repository root with its pinned Lean toolchain, Python 3 and GNU `time`:

```sh
lake build --wfail +Silmaril.Prelude.Bits.Checked.Tests \
  +Silmaril.Prelude.Bits.ConversionChecks +Silmaril.Prelude.Bits.KernelExamples
python3 -I benchmarks/kernel-bits/conversions.py --output /tmp/kbits-conversions
make check CHECK_TARGETS='+Silmaril.Prelude.Bits.Checked.Tests +Silmaril.Prelude.Bits.ConversionChecks +Silmaril.Prelude.Bits.KernelExamples'
```

The script saves each generated Lean source and its log, fixture SHA-256 hashes,
toolchain, resource settings, and CSV results outside the repository. The fixture
has octet `i = (73*i + 19) mod 256`. Each probe checks a concrete equality by
`rfl`; expected values come from Python's byte-to-integer conversion. The routes are:

| Route | Kernel expression being checked |
|---|---|
| import-packed | `ofKBytes bytes = leaf (8*n) v` |
| import-list | `ofList (bytes.toList.flatMap Packed.octetBits) = leaf (8*n) v` |
| export-packed | `(ofKBytes bytes).toKBytes? = some bytes` |
| export-list | `(ofList (ofKBytes bytes).toList).toKBytes? = some bytes` |

Import relabels lengths and preserves packed values; aligned export relabels
back. These checks deliberately do not force the stored integer on the packed
route. The list routes force the explicit decoding and re-encoding. This is a
comparison with that standard-view route, not a claim about every possible list
implementation or compiled evaluator.

Each route tries heartbeat caps 2,000, 20,000, and 200,000, stopping at the first
success. These are **passing caps, not measured minimum heartbeat counts**.
Every process has a 1024 MiB Lean memory limit, 16 MiB Lean thread stack,
`maxRecDepth 100000`, `exponentiation.threshold 1000000`, and a 20-second wall
limit. Resource failures remain failures in the CSV; unexpected Lean errors make
the script exit unsuccessfully. The committed checks are the regression gate.

## Observed envelope (2026-12-02)

On Lean `nightly-2026-11-05` in a Linux x86-64 sandbox, using the settings above:

| Octets | Packed import/export passing cap | List import/export passing cap |
|---:|---:|---:|
| 64 | 2,000 / 2,000 | 20,000 / 20,000 |
| 256 | 2,000 / 2,000 | 20,000 / 20,000 |
| 1,024 | 2,000 / 2,000 | neither passed; stack overflow at cap 200,000 |

The failed 2,000-cap list probes report heartbeat exhaustion. At 1,024 bytes,
import reached the stack limit at caps 20,000 and 200,000; export exhausted
20,000 heartbeats and reached the stack limit at 200,000. These failures are
specific to this reduction route and the fixed stack, not semantic limitations
of `KBits`. The raw generated sources, logs, hashes, CSV, and process resource
measurements are emitted to the requested output directory. The original run's
packed routes took about 1.94–2.03 seconds including launcher startup; the
successful list routes took about 2.07–2.61 seconds. These small differences are
within the scope cautions below.

## Scope and costs

`ofKBytes` traverses tree nodes and reuses each packed natural number. A checked
import also traverses the tree to validate caches. `toKBytes?` can reuse aligned
leaves; a tree with unaligned seams requires packed window joins. The direct
conversion probes use one aligned leaf and do not measure those joins. Existing
window probes do.

Packed windows still pay for mask construction and large-number operations,
whose cost depends on operand size. Heartbeats count allocations, not GMP time.
Wall time and peak RSS reported by this script include `lake env lean` startup.
One run per route is not enough to infer small timing differences. Larger files,
deeper ropes, and unaligned joins need separate measurements; the 1 GiB memory
limit is a guard, not a demonstrated maximum working size.
