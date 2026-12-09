# Checking SQLite varint paths with Z3

For every unsigned 64-bit word, check both `runPut → runGet → runLength`
and `runHelper → runGet → runLength` on the pinned SQLite 3.50.4 Ghidra
p-code. Get reads the bytes produced by put. The two entries must produce
the same canonical wire and decoded word. Their scratch effects and access
order can differ, so each is checked against its own complete raw trace.

## Run offline

Use the [pinned Lean toolchain](../../../lean-toolchain) with Lake,
`sha256sum`, Python 3.10+ and the Z3 Python bindings. The standalone
Lake project uses core Lean. Tested with Python 3.13.5 and Debian 13
packages `python3-z3` and `z3` version `4.13.3-1`. From the repository root, run

```sh
python3 -B tools/ghidra-varint/paths/check.py
```

To regenerate the queries and check the entire answer stream independently
of the Python driver, use the Z3 command line.

```sh
set -eu
out=$(mktemp -d)
python3 -B tools/ghidra-varint/paths/check.py --out "$out"
z3 -smt2 "$out/replay.smt2" > "$out/actual"
diff -u "$out/replay.expected" "$out/actual"
```

Expect 20 paths, 421 conditional branches, 444 data accesses, 60 concrete
Lean comparisons and 90 solver answers (23 `sat`, 67 `unsat`).
Each labeled query starts with a fresh solver. An unexpected answer,
including `unknown`, fails the run. The replay command checks the exit
status and exact output, including missing and extra answers.

## Inputs and observations

The [length](../README.md#reproduce-the-snapshot) and
[codec](../codec/README.md#reproduce-the-bytes-and-lift) guides describe the
public-domain C excerpts, compiler and SLEIGH regeneration. The driver checks
both source/byte/fixture manifests and builds both Lean `Checks` modules
with `--wfail`, including their axiom audits. [Export.lean](Export.lean)
serializes `Varint.code` and the result of `Codec.decode Codec.code` from
the typed Lean fixtures. [check.py](check.py) pins the full exported packet
arrays, including padding and flag operations.

* Memory starts at 0 with 80 uninitialized bytes and an empty event list.
  The buffer occupies 16–24, the result 32–39 and scratch 54–63. RSP is 64.
  Each call resets registers as in the Lean entry points. Only the caller
  state passes between calls. The exact three-operation return sequence
  models successful linkage outside the data trace.
* For group count `g`, put and get return `min(g, 9)` and length returns
  `g`. Words from `2^63` through `2^64 − 1` therefore return `9, 9, 10`.
  The expected wire uses seven payload bits per digit, with eight in the
  final byte of the nine-byte form. The result store must contain the
  original word in little-endian order.
* Compare the base, every optional byte and every event after put and at
  the end. Each event carries kind, region, address, size and value. In
  the scratch path PC 59 reads the marked byte, stores the cleared byte and
  reads it three more times for SF, ZF and PF. All five accesses stay in
  order. No [trace projection](../codec/README.md#exact-and-projected-traces)
  is applied to the comparison.

## How coverage works

The ten unsigned intervals have cuts at 0, `2^7, 2^14, …, 2^63` and
`2^64` (exclusive). Z3 checks for gaps and overlaps. For each entry and
interval, [walk.py](walk.py) uses the low endpoint to choose branch
directions and memory indices. It computes register and memory values as
bit-vector expressions in the original word. Temporaries reset at each
instruction. Invalid accesses, uninitialized reads, unsupported operations
and exhausted fuel fail the run. Fuel is 133 instructions per codec call
and 32 for length.

The interval must be satisfiable. Three separate queries then ask if **any**
branch direction, effective address or observation can disagree. Each
assumes only the interval. A first divergence from the chosen path would
violate a branch or address equality. Thus the fixed indices, initialized
cells, instruction count and access order apply throughout the interval
when those queries return `unsat`. The observation query compares the
walk against wire digits, memory images and events constructed directly
from the input bits. At the low, middle and high words, the driver compares
the symbolic outcomes with the production Lean calls, which are also
checked against `Codec.Expected` and `measured`.

## Negative controls and trust

Three typed edits pass structural validation and fail exact decoding with
`profileMismatch`. Each evades the low, middle and high comparisons in
its tested interval. Z3 must find the intended violation and rule out
any discrepancy with its trigger on the low endpoint's path.

| Packet | Entry and interval | Trigger and effect |
| --- | --- | --- |
| 205 | Public put, two groups | 137 takes the helper path and adds scratch effects. |
| 59 | Helper, two groups | Low seven bits equal 9. One flag read moves to scratch byte 1. At 137 every caller byte and return stays the same. |
| 128 | Helper, nine groups | `2^56 + 37` flips the low bit of the ninth byte and the decoded word. |

At a triggering word the driver walks each edited path anew and compares
with Lean's lower-level `Codec.invoke` followed by production get and
length. Lean also checks that `projectPut?` refuses the changed outcome.
Two further queries reject swapping the get reads or marking an unwritten
buffer byte as initialized to zero throughout the two-group helper interval.

The kernel checks [length agreement](../../../Silmaril/Machine/Ghidra/Varint/Thms.lean)
and [codec admission](../../../Silmaril/Machine/Ghidra/Varint/Codec/Thms.lean).
Full-width round-trip agreement is a **solver result**. It trusts the exporter,
symbolic interpreter, specification and Z3. The concrete comparisons test
the correspondence with Lean. They do not prove that correspondence for
every word. This check covers only the fixed layout, initial image and
canonical put output. It makes no claim about arbitrary get input, faults,
other programs, compiler or lift correctness, or execution on hardware.
