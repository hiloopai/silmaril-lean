# SQLite length on REMS Sail x86

The oracle starts at `x86_fetch_decode_execute` in the
[ACL2-derived Sail snapshot](https://github.com/rems-project/sail-x86-from-acl2/tree/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model).
It fetches [the 33 bytes](../length.hex) at RIP zero. Their decoded SHA-256 is
`dfc3f00883926a730c471575e548128850d6ca6c0d41d5c749a6f7296262ae1d`.
There is no p-code, disassembler or length specification in the oracle.

## Rebuild and run

On x86-64 Linux with curl, tar, gcc, GMP and zlib development headers and
Python 3, choose a **new** directory outside the checkout.

```sh
tools/ghidra-varint/oracle/build.sh /tmp/sail-length
```

[build.sh](build.sh) verifies both source and binary archives before unpacking.
The [Sail 0.20.3 binary](https://github.com/rems-project/sail/releases/tag/0.20.3-binary)
identifies compiler revision `60695b1ea377048f0adc39c62671cd099b2ed9f6` and
includes Z3 4.13.0 for Sail type checking. The compiler emits upstream
warnings, saved in `sail.log`. [generated.sha256](generated.sha256) pins the
adapted prelude and the entire generated C and header for adapter revision 2
(with upstream memory-read logging). An absolute
`ORACLE_ARCHIVES` path can supply the same two archives offline. The
reference host uses Debian GCC 14.2.0-19, GMP 6.3.0 and Python 3.13.5.
Upstream sources and generated C stay in the build directory.

## Memory and retirement

At the final byte lookup in `prelude.sail`'s `rb`, pass the original access
tag to the memory adapter before `memi` erases it. Call the upstream
`log_memory_read` with each returned byte. Both replays check the ordered
log and then exclude it from the function observation. All address checks, byte
assembly, decoding and instruction functions remain upstream. The model uses
64-bit mode and application view. Fetch (`:X`) reads immutable code and data
(`:R`) reads a separate byte map. The eight stack bytes at RSP 8 deliberately
overlap *numerically* with code. Entry RSP is 8 modulo 16 and post-pop RSP is
16. This is an abstract address space with readable low addresses.

[The concrete driver](run.c) checks model status before and after each call,
rejects exceptions, missing bytes, untagged reads and stores, and stops
immediately after a successful C3 step with eight data reads, the popped RIP
and updated RSP. It does not fetch the caller's next instruction. It avoids
the upstream halt wrapper, which catches errors and returns a count.
An untaken short branch reads only its opcode. The SIB NOP at 11 consumes
five code bytes and reads no data. [Tests](test_run.py) check both returns,
all digit boundaries, stopped states, incomplete stacks, noncanonical
targets and fuel exhaustion. Concrete executions cover only the C runtime's
choice of undefined values and the sampled inputs.

## Replay the all-input result

With the repository's [Lean toolchain](../../../lean-toolchain), run the
offline checks in the local core-only Lake project.

```sh
tools/ghidra-varint/oracle/check.sh
```

To also replay the independent specialization and the Ghidra lift, first
run the build above, then use CPython 3.13 on x86-64 Linux.

```sh
python3.13 -m venv /tmp/length-check
. /tmp/length-check/bin/activate
pip install --only-binary=:all: --require-hashes -r tools/ghidra-varint/oracle/requirements.txt
tools/ghidra-varint/oracle/check.sh /tmp/sail-length
```

The full check compares both generated Lean snapshots byte for byte,
compares ten native traces with the symbolic results, and requires a one-byte
shift edit to change the derived expression. Both modes verify the fixture
and snapshot hashes, build the two check modules with warnings fatal, audit
transitive theorem axioms and run `leanchecker --fresh` on the oracle checks.
The offline check verifies the independent literal and row certificates.
It relies on the external provenance and specialization of the oracle. The root Lake target is
`+Silmaril.Machine.Ghidra.Oracle.Checks`.

[reject.sh](reject.sh) tests the theorem build itself in a disposable
copy. It bypasses file hashes, changes each of six candidate artifacts
separately and requires a Lean error in the oracle modules.

```sh
tools/ghidra-varint/oracle/reject.sh
```

## What the theorem says

[Thms.lean](../../../Silmaril/Machine/Ghidra/Oracle/Thms.lean) exposes the
following results for the [extracted machine](../../../Silmaril/Machine/Ghidra/Oracle/Defs.lean).
The connection to independent Sail execution depends on the
[trusted specialization and profile](TRUST.md). The kernel does not verify
the compiler or the extractor.

| Theorem | Guarantee |
| --- | --- |
| `certified`, `certificate_unique` | The source image equals the independent 33-byte literal. All fetch slices and projected step fields match, including unreachable padding, and no other rows are admitted. |
| `accepted`, `candidate_sound` | The proposed Ghidra packets equal the independent complete packet pin and cover the bytes. An accepted proposal executes successfully and agrees with the source observation. |
| `linked_exists`, `linked_byte` | A readable return slot exists. Linkage fixes all eight little-endian data bytes. |
| `retired` | For every unsigned 64-bit input and incoming RAX, either ZF, valid linkage and at least 32 steps, RET succeeds with RIP equal to the popped address, RSP 16, RDI zero, ZF set and full RAX equal to the group count. |
| `sound`, `registers_agree` | Both executions succeed. The function observations agree on EAX and data. The raw executions also agree on final RDI and RAX for any sufficient budgets. |
| `same_behaviors` | On any common input domain, every source pair is covered by the target and every target pair is permitted by the source. |
| `domain_mono`, `translation_mono` | Enlarging the translated input domain preserves previously admitted pairs and source coverage. |
| `fuel_stable`, `length_mono` | Extra fuel preserves an already successful projected execution. Separately, the count is nondecreasing in the unsigned input. |

Zero yields one group. Words with bit 63 set yield ten. This is the
[seven-bit group count](../README.md), distinct from SQLite's serialized
length capped at nine. The result applies to this translation instance only.

An application can import the public header directly.

```lean
module
import Silmaril.Machine.Ghidra.Oracle.Thms
open Silmaril.Machine.Ghidra
open Oracle

example (m : Memory) (addr : Nat) (h : Linked m addr) (x ax : UInt64) (zf : Bool) :
    ∃ t, invoke image m 32 x ax zf = .ok t ∧ Varint.runLength x m = .ok (observe m t) :=
  sound m addr 32 h (by decide) x ax zf
```
