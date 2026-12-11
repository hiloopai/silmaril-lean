# Short SQLite varints in Ghidra p-code

Lean proves that the [SQLite 3.50.4 fixture](../../../Silmaril/Machine/Ghidra/Varint/Codec/Fixture.lean)
implements the public put for **0 through 16383** and the public get for
**one or two bytes**, including noncanonical inputs and access faults.
The [theorems](../../../Silmaril/Machine/Ghidra/Varint/Short/Thms.lean)
derive an outcome from the input, layout and caller memory. They require
no execution, termination or agreement premise.

## Reproduce offline

With the [pinned Lean toolchain](../../../lean-toolchain) on `PATH`, run
from the repository root.

```sh
./tools/ghidra-varint/short/check.sh
```

This checks the [length](../SHA256SUMS) and [codec](../codec/SHA256SUMS)
hashes, builds the proofs and [regressions](../../../Silmaril/Machine/Ghidra/Varint/Short/Checks.lean)
with warnings fatal, and replays the theorem header and its dependencies
in a fresh kernel environment with `leanchecker --fresh`. The audit checks
every declaration in the header for transitive axioms outside
`propext`, `Classical.choice` and `Quot.sound`. The [local Lake project](../lakefile.toml)
uses only the Lean distribution. The root Lake build target is
`+Silmaril.Machine.Ghidra.Varint.Short.Checks`.

For an event-by-event example and a larger executable comparison, run

```sh
./tools/ghidra-varint/codec/check.sh --trace 134
./tools/ghidra-varint/codec/check.sh --sweep
```

## What the kernel proves

Import `Silmaril.Machine.Ghidra.Varint.Short.Thms`. The
[arithmetic specifications](../../../Silmaril/Machine/Ghidra/Varint/Short/Defs.lean)
use division and remainder, with the caller's checked memory operations.
The [full codec specification](../../../Silmaril/Machine/Ghidra/Varint/Codec/Expected.lean)
constructs the wire digits, scans input and edits the memory array independently.

| Theorems in `Short` | Guarantee |
| --- | --- |
| `put_eq`, `get_eq` | `Codec.runPut` and `Codec.runGet` equal `putSpec` and `getSpec`. |
| `put_expected`, `get_expected` | The same calls equal `Codec.Expected.put false` and `Codec.Expected.get`, including every event and byte. |
| `checked_put`, `checked_get` | `Codec.invokeChecked Codec.code` agrees at every fuel of at least 12 and 16 instruction markers, respectively. |
| `put_ok`, `get_one`, `get_two` | Backing for the stores and initialized input for get suffice for success on a valid layout. |
| `width_eq_measured`, `roundtrip` | Canonical short put and subsequent get both return the measured count. The final store event and all eight result bytes recover the original word. |
| `exec_iff`, `execs_iff`, `inDomain_of_no_get` | A single call or any admissible finite sequence has exactly one completed outcome. |

For example, the following needs only the public header.

```lean
module
import Silmaril.Machine.Ghidra.Varint.Short.Thms

open Silmaril.Machine.Ghidra.Varint

example (x : UInt64) (s : Codec.State) (l : Codec.Layout) (hx : x.toNat < 16384) :
    Codec.runPut x s l = Codec.Expected.put false l x s :=
  Short.put_expected x s l hx
```

## Data accesses and faults

Let `B` be the buffer address and `R` the result address. Each row gives
the chronological data accesses on success. Each get writes one eight-byte
little-endian word. The instruction count includes the return packet.

| Path | Accesses in order | Return | Instructions |
| --- | --- | ---: | ---: |
| Put `x < 128` | Store `x` at `B` | 1 | 5 |
| Put `128 ≤ x < 16384` | Store `x % 128` at `B+1`, then `128 + x / 128` at `B` | 2 | 12 |
| Get `a < 128` | Load `a` at `B`, store `a` at `R` | 1 | 8 |
| Get `a ≥ 128`, `b < 128` | Load `a` at `B`, load `b` at `B+1`, store `(a − 128) × 128 + b` at `R` | 2 | 16 |

`shortInput s l` excludes only two initialized continuation bytes. For
example, `80 00` in hex decodes to zero and consumes two bytes. A single
terminating byte leaves all following input unread. Missing and uninitialized
bytes are in scope.

[Layout validity](../../../Silmaril/Machine/Ghidra/Varint/Codec/Memory.lean)
requires disjoint buffer, result and stack reservations within the 64-bit
address space. An invalid layout gives `badLayout`. The backing array may
start at any address and cover only part of a reservation. Failure exposes
only the first diagnostic. A missing span gives `bounds kind addr size`
and a mapped but unknown input byte gives `uninitialized addr`. Success
includes the original base, complete byte array with initialization status,
and the existing event prefix followed by the exact accesses above.
No backing for scratch or initialization of output bytes is required.

[Finite calls](../../../Silmaril/Machine/Ghidra/Varint/Short/Calls.lean)
use a separate existential fuel witness for each checked codec invocation
and exclude `exhausted`. Length uses the [proved register-only call](../README.md)
for any unsigned word. Arbitrary mixes of lengths and short puts are in
scope on every state. Each reached get requires `shortInput` on the state
computed by the preceding specifications. A fault ends the sequence.
For a sequence satisfying `InDomain`, applying `execs_iff` with
`y = callsSpec cs s l` proves existence. The other direction proves uniqueness.

## Proof and limits

The [admission proof](../../../Silmaril/Machine/Ghidra/Varint/Codec/Thms.lean)
validates all 194 instruction markers and admits exactly `Codec.code`.
The [put](../../../Silmaril/Proofs/Machine/Ghidra/Varint/Short/Put.lean)
and [get](../../../Silmaril/Proofs/Machine/Ghidra/Varint/Short/Get.lean)
proofs reduce the raw interpreter on that list. They account for the
carry and zero flags at the put branches, signed byte tests at the get
branches, partial register writes, shifts, masks and ordered memory operations.
[Array equality](../../../Silmaril/Proofs/Machine/Ghidra/Varint/Short/Writes.lean)
and [scanner agreement](../../../Silmaril/Proofs/Machine/Ghidra/Varint/Short/Expected.lean)
connect execution to the independent model. [Fuel monotonicity](../../../Silmaril/Proofs/Machine/Ghidra/Varint/Short/Finite.lean)
rules out a different completed outcome at a smaller budget.

Neither short public path enters the helper. At [PC 59](../codec/README.md#exact-and-projected-traces)
the helper reads and clears scratch byte zero, then reads it **three more
times** for SF, ZF and PF. The separate helper regression on 134 requires
all eleven put events, including these loads and the later copy reads.
No trace projection is used in the theorems.

Two edited programs pass structural validation and fail exact admission.
At the lower-level interpreter, reversing the two stores preserves the
final bytes but changes their trace and first possible fault. Narrowing the
decoder mask changes the stored result for `ff 7f` from 16383 to 8191
while preserving the count. Other checks cover insufficient fuel, partial
backing near the address limit and counterexamples outside the short domain.

The proof starts at the typed p-code snapshot. The [source and regeneration guide](../codec/README.md#reproduce-the-bytes-and-lift)
identifies the [public-domain SQLite excerpt](https://www.sqlite.org/copyright.html),
compiler and SLEIGH inputs. The theorem does not certify C compilation,
linking, lifting, serialization, native execution or arbitrary p-code.
The interpreter assumes valid caller linkage and abstracts the complete
return packet, including its stack read and pointer update. Direct helper
calls, longer encodings and decoding beyond byte two are outside the short
correctness proof.
