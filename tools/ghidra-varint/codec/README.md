# SQLite varint put and get in raw Ghidra p-code

Lean executes the [SLEIGH lift](../../../Silmaril/Machine/Ghidra/Varint/Codec/Fixture.lean)
of SQLite 3.50.4's `sqlite3PutVarint`, its helper `putVarint64`, and
`sqlite3GetVarint`. The [length example](../README.md) supplies the third
call in a round trip. For a word with bit 63 set, the three returns are
**9 bytes written, 9 bytes consumed, 10 seven-bit groups**. The
[wire format](https://www.sqlite.org/fileformat2.html#b_tree_pages)
uses all eight bits of the ninth byte.

## Run offline

From the repository root, with the [pinned Lean](../../../lean-toolchain) on
`PATH`, run

```sh
./tools/ghidra-varint/codec/check.sh
./tools/ghidra-varint/codec/check.sh --trace 129
./tools/ghidra-varint/codec/check.sh --trace 18446744073709551615
./tools/ghidra-varint/codec/check.sh --sweep
```

The script checks both sets of hashes and builds both sets of regressions
with warnings fatal in the [core Lean project](../lakefile.toml). The default
driver compares 37 round trips per entry. `--trace` accepts one unsigned
decimal word and prints the wire bytes and **every raw data event** for both
entries. `--sweep` checks all 16,384 words below 2¹⁴ and 256 deterministic
samples in each remaining seven-bit group-count band, for 36,864 round trips.
The last two bands both use nine wire bytes. No C compiler, lifter or solver
is needed for these commands.

## Interface and checks

Import [Codec.Defs](../../../Silmaril/Machine/Ghidra/Varint/Codec/Defs.lean)
for execution or [Codec.Thms](../../../Silmaril/Machine/Ghidra/Varint/Codec/Thms.lean)
for the admission theorems. For example, thread the caller through two
independent invocations.

```lean
module
import Silmaril.Machine.Ghidra.Varint.Codec.Defs
open Silmaril.Machine.Ghidra.Varint.Codec

def roundTrip (x : UInt64) (s : State) (l : Layout) :
    Except Fault (UInt64 × UInt64 × State) := do
  let (written, encoded) ← runPut x s l
  let (consumed, final) ← runGet encoded l
  return (written, consumed, final)
```

Use `runHelper x s l` to enter the helper directly. For supplied packets,
use `invokeChecked raw entry l x s`. A get takes its input from caller
memory and ignores `x`. The lower-level `invoke` bypasses admission for
tests of edited programs.

- [Decode](../../../Silmaril/Machine/Ghidra/Varint/Codec/Decode.lean) reads
  typed packet syntax. Its closed constructors fix the supported operations,
  arities, register names and RAM space. `validate` checks contiguous spans,
  instruction boundaries, control flow, widths, writable destinations,
  constants, unique-space alignment and definition before use. The only
  permitted jump across functions is the direct jump from PC 207 to PC 0.
  `decode` additionally requires equality of the entire list with `code`.
- Lean's kernel reduces `validate code` in `validated`. `decode_code` and
  `decode_iff` prove successful admission exactly for the pinned syntax,
  including padding. `invokeChecked_code` proves that the fixed entry points
  can use this code directly for any caller, layout and fuel.
- [Run](../../../Silmaril/Machine/Ghidra/Varint/Codec/Run.lean) interprets the
  original operations in order, including flag computations, register aliases,
  extensions, branches and memory accesses. Temporaries start empty at each
  instruction. Fuel counts IMARKs including the return. An eight-digit
  public put uses all 133 steps, of which 128 are in the helper.
- [Expected](../../../Silmaril/Machine/Ghidra/Varint/Codec/Expected.lean)
  computes digits by division, decodes by accumulation, predicts each scratch
  access from the digits and updates bytes independently. The interpreter
  has no dependency on these expectations.
  [Trials.replay](../../../Silmaril/Machine/Ghidra/Varint/Codec/Trials.lean)
  compares the full state and returns after each call, reads back the wire
  and little-endian result separately, and checks that length preserves the
  caller. The shortest wire length is compared with `min (measured x) 9`.
  A standalone get can also consume a nonminimal encoding.

## Caller and observation

[Layout and State](../../../Silmaril/Machine/Ghidra/Varint/Codec/Memory.lean)
model a flat byte address space. RDI holds the buffer address. RSI holds
the input word for put or the result address for get. RSP locates the helper's
ten-byte scratch array. Other registers and flags start at zero. Put returns
the low 32 bits of RAX and get the low eight bits, presented as `UInt64`.

| Region | Default byte addresses | Use |
| --- | --- | --- |
| `buffer` | 16–24 | Up to nine bytes on the wire |
| `result` | 32–39 | One eight-byte little-endian store |
| `scratch` | 54–63 | Helper array starting at RSP − 10 |
| Caller linkage | 64–71 | Reserved, outside the data observation |

A layout may relocate these disjoint intervals within the unsigned 64-bit
address space. `State.bytes` starts at `State.base`. By default it has
80 uninitialized cells and the event array is empty. A successful access
appends its kind, region tag, absolute address, width in bytes and unsigned
payload. This includes repeated reads and one event for a wide store.
Calls preserve the event prefix, untouched bytes and their initialization
status. A fault exposes only the first diagnostic. An incomplete span
reports `bounds kind addr size` before any access, and an absent byte
within a mapped span reports `uninitialized addr`.

As in the length example, only the complete `LOAD RIP,[RSP]`,
`INT_ADD RSP,RSP,8`, `RETURN RIP` packet represents a return. Valid caller
linkage is assumed. The model omits the return-address read and stack update.

## Exact and projected traces

The default comparison includes all raw data traffic. Public two-byte put
stores buffer offsets 1 then 0. Both entries store a nine-byte encoding in
order 8 down to 0. Other helper calls save digits in scratch, clear the
continuation bit of scratch byte 0, then copy in reverse.

For a scratch path with `n` wire bytes, let `p` be the caller's event count
before put. The following indices are zero-based. Every access in this
table has tag `scratch` and width 1.

| Event index | IMARK PC / operation index | Access |
| --- | --- | --- |
| `p + n` | 59 / 3 | Read byte 0 with the continuation bit set |
| `p + n + 1` | 59 / 5 | Write the cleared byte 0 |
| `p + n + 2` through `p + n + 4` | 59 / 6, 8, 10 | Read the cleared byte for SF, ZF and PF |
| `p + n + 5` | 96 / 0 | Read byte `n − 1` to begin the copy |

[projectPut?](../../../Silmaril/Machine/Ghidra/Varint/Codec/Trials.lean)
is an optional comparison for models with only the read and write needed to
clear the bit. It requires the complete successful put outcome to match the
exact expectation first. It removes only the three indexed flag reads.
For a one-byte helper put the copy load is identical to those three and
must survive. Events carry no instruction PC. Use the checked program
to establish instruction identity. Projection alone cannot attest the
origin of indistinguishable events.

| Path | Raw events for put + get | With projection |
| --- | ---: | ---: |
| Public put, 1 or 2 bytes | `2n + 1` | `2n + 1` |
| Scratch, 1–8 bytes | `4n + 6` | `4n + 3` |
| Either entry, 9 bytes | 19 | 19 |

These counts exclude the caller prefix. For 129, public put and get produce
5 events. Direct helper and get produce 14 raw or 11 projected events.
Eight-byte round trips produce 38 raw or 35 projected events.

## Regressions and assurance

[Checks](../../../Silmaril/Machine/Ghidra/Varint/Codec/Checks.lean) also
exercises every bit position, all nine size transitions, mixed calls with
a nonempty prefix near the top of the address space, overlong input, trailing
bytes and all 256 ninth-byte values. Fault checks cover both short stores,
scratch and reverse stores, missing input at each byte, partial result spans,
invalid layouts and insufficient fuel.

Four well-typed edits pass structural validation and fail exact admission.
Running three of them through `invoke` changes a short encoding, loses bit 7
of the ninth byte, or drops a flag read while preserving memory and the
return. Moving a reload past the SF computation preserves even the observed
events. Only the syntax check catches that edit. The projection tests reject
missing, additional, mistagged, reordered and altered events as well as
changes to the count or memory. Transitive axiom checks allow only `propext`,
`Classical.choice` and `Quot.sound`.

The kernel theorems here establish admission and the connection to the
fixed entry points. Codec correctness and trace agreement are executable
checks on the tested inputs. The [length theorems](../../../Silmaril/Machine/Ghidra/Varint/Thms.lean)
cover every unsigned word. Compilation, translation by SLEIGH and
correspondence with native execution are outside these results.

## Reproduce the bytes and lift

[codec.c](codec.c) supplies types and attributes followed by the verbatim
[public-domain](https://www.sqlite.org/copyright.html) excerpt from
[SQLite 3.50.4](https://www.sqlite.org/2025/sqlite-amalgamation-3500400.zip),
`sqlite3.c` lines 36688–36900. [build-bytes.sh](build-bytes.sh) uses the same
compiler flags as the length example and links the three function sections
at offset zero to resolve the tail jump. It checks the symbol offsets and
sizes and compares the complete image with [codec.hex](codec.hex).

| Symbol | Offset | Bytes | IMARKs | Operations |
| --- | ---: | ---: | ---: | ---: |
| `putVarint64` | 0 | 191 | 47 | 330 |
| `sqlite3PutVarint` | 192 | 65 | 18 | 98 |
| `sqlite3GetVarint` | 272 | 512 | 126 | 1,562 |
| Alignment between functions | 191, 257 | 16 | 3 | 4 |
| Total | | 784 | 194 | 1,994 |

The SHA-256 of the 784 decoded bytes is
`160d859e26b32a4ae9ccad2024703abcbcb25391b0a8a1f2ba99cc16c58fed81`.
[SHA256SUMS](SHA256SUMS) pins the excerpt, hex and Lean snapshot.
[regenerate.py](regenerate.py) verifies the byte digest, pypcode version,
compiled language and processor specification before translating. It checks
register offsets and widths, resolves memory spaces to RAM, checks coverage,
rejects unknown operations and compares the generated text byte for byte.
Identical lists and literal tails share definitions.

The reference platform is Debian x86-64 with GCC 14.2.0-19, binutils 2.44-3
and Python 3.13. To rebuild offline, run
`./tools/ghidra-varint/codec/build-bytes.sh`. To check the excerpt against
the amalgamation and repeat the lift, run the following from the repository
root. The [length guide](../README.md#reproduce-the-snapshot) records the
amalgamation and [pypcode wheel](https://pypi.org/project/pypcode/3.3.3/)
digests.

```sh
set -eu
tmp=$(mktemp -d)
curl -fsSL https://www.sqlite.org/2025/sqlite-amalgamation-3500400.zip -o "$tmp/sqlite.zip"
echo "1d3049dd0f830a025a53105fc79fd2ab9431aea99e137809d064d8ee8356b032  $tmp/sqlite.zip" | sha256sum -c
unzip -p "$tmp/sqlite.zip" sqlite-amalgamation-3500400/sqlite3.c > "$tmp/sqlite3.c"
./tools/ghidra-varint/codec/build-bytes.sh "$tmp/sqlite3.c"
python3.13 -m venv "$tmp/venv"
echo 'pypcode==3.3.3 --hash=sha256:2cdfd0c89c24c13fe0f04f570adc3369c39a3c3c5696b86178f74f436a3f7500' > "$tmp/req.txt"
"$tmp/venv/bin/pip" install --only-binary=:all: --require-hashes -r "$tmp/req.txt"
"$tmp/venv/bin/python" tools/ghidra-varint/codec/regenerate.py
```
