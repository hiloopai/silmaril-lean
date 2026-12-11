# Ghidra SLEIGH and SQLite's seven-bit group count

This example executes the **raw p-code** of the 33-byte `sqlite3VarintLen`
function in Lean. It counts one group for zero and ten for any word with bit
63 set. SQLite's [serialized format](../../Silmaril/Formats/Sqlite/Varint/Defs.lean)
uses at most nine bytes because the ninth byte can hold eight bits.

## Check offline

With the [pinned Lean toolchain](../../lean-toolchain) installed, run

```sh
./tools/ghidra-varint/check.sh
```

The script checks [three file hashes](SHA256SUMS) and builds the proofs and
[regressions](../../Silmaril/Machine/Ghidra/Varint/Checks.lean) with warnings
fatal. Its local Lake configuration uses only core Lean. In the root project
the same target is `lake build --wfail +Silmaril.Machine.Ghidra.Varint.Checks`.

The checks cover zero, the maximum word, both sides of all nine digit
boundaries, EAX wraparound, carry and zero extension. Changing the shift at
offset 19 from seven to eight changes the result for 16384 from 3 to 2.
Other checks require specific errors for insufficient fuel, an invalid branch
destination, a width mismatch, a temporary from a previous instruction and
an altered return load. The four public theorems are audited for transitive
axioms against `propext`, `Classical.choice` and `Quot.sound`.

## Lean interface

Import [Defs](../../Silmaril/Machine/Ghidra/Varint/Defs.lean) for execution or
[Thms](../../Silmaril/Machine/Ghidra/Varint/Thms.lean) for the checked contract.

```lean
module
import Silmaril.Machine.Ghidra.Varint.Thms
open Silmaril.Machine.Ghidra.Varint

example {σ : Type} (x : UInt64) (s : σ) :
    runLength x s = .ok (measured x, s) :=
  length_eq x s
```

Use `()` if only the count matters. The caller value can also contain a byte
map and an ordered event history. It passes through unchanged because the
supported operations have no access to caller data. The count comes from EAX.

- `finished` proves success of `execute code fuel 0 r` for any 64-bit input
  in RDI and at least 32 instructions of fuel. Final RDI is zero and full
  RAX holds the group count, independently of incoming flags and RAX.
- `length_eq` specializes execution to the public observation above.
- `group_count` characterizes `measured x` as the least positive `n` with
  `x < 128^n`. `measured_eq_ten_iff` identifies exactly when `n = 10`.

## Proof boundary

The [snapshot](../../Silmaril/Machine/Ghidra/Varint/Fixture.lean) records all
10 instruction markers and 98 p-code operations, including padding. Identical
operation lists share definitions. The [interpreter](../../Silmaril/Machine/Ghidra/Varint/PCode.lean)
uses byte widths, aliases EAX with the low half of RAX, evaluates the flag
writes, and starts each instruction with fresh unique-space temporaries.
The [proof](../../Silmaril/Proofs/Machine/Ghidra/Varint/Run.lean) reduces the
entry and loop packets and tracks the remaining digits until a return.

Both returns must match the complete sequence `LOAD RIP,[RSP]`,
`INT_ADD RSP,RSP,8`, `RETURN RIP`. This represents a function return under
the assumption of valid caller linkage. The stack read, return address and
updated stack pointer are outside the observation. Other loads and returns
fail. The profile has no store operation. It covers only this function.

The theorem starts at the concrete p-code in Lean. Compilation, SLEIGH
translation, serialization and fidelity to x86 execution are outside the
proof. The register model uses natural numbers for unsigned values and
assumes well-sized inputs for correspondence to p-code. The lower-level
interpreter is intended for this snapshot and its test edits. It does not
certify arbitrary instruction streams.

## Reproduce the snapshot

1. [length.c](length.c) contains the verbatim five-line function from
   [SQLite 3.50.4](https://www.sqlite.org/2025/sqlite-amalgamation-3500400.zip),
   `sqlite3.c` lines 36946–36950, plus the declarations needed to compile it.
   SQLite [dedicates this code to the public domain](https://www.sqlite.org/copyright.html).
2. [build-bytes.sh](build-bytes.sh) compiles just the excerpt with GCC
   `-O2 -DNDEBUG` and extracts `.text.sqlite3VarintLen` with GNU objcopy.
   It compares the bytes to [length.hex](length.hex). The reference compiler
   is Debian GCC 14.2.0-19 with binutils 2.44-3 on x86-64 Linux.
3. [regenerate.py](regenerate.py) checks the byte digest before translating
   at offset zero with [pypcode 3.3.3](https://pypi.org/project/pypcode/3.3.3/)
   and Ghidra's `x86:LE:64:default` SLEIGH language. It pins the compiled
   language and processor specification, checks marker coverage and register
   identities, resolves the load's address space to RAM and rejects unknown
   operations. It compares the generated Lean text byte for byte without
   overwriting the snapshot.

For optional regeneration on the reference platform, run

```sh
./tools/ghidra-varint/build-bytes.sh
python3.13 -m venv /tmp/ghidra-varint
/tmp/ghidra-varint/bin/pip install --only-binary=:all: pypcode==3.3.3
/tmp/ghidra-varint/bin/python tools/ghidra-varint/regenerate.py
```

| Input | SHA-256 |
| --- | --- |
| SQLite amalgamation ZIP | `1d3049dd0f830a025a53105fc79fd2ab9431aea99e137809d064d8ee8356b032` |
| `sqlite3.c` | `e3f5d6901e7492af4a1fc8c4d745cae84c264942524c3fbfc02b82a5ca8818c8` |
| 33 decoded function bytes | `dfc3f00883926a730c471575e548128850d6ca6c0d41d5c749a6f7296262ae1d` |
| pypcode 3.3.3 CPython 3.13 manylinux x86-64 wheel | `2cdfd0c89c24c13fe0f04f570adc3369c39a3c3c5696b86178f74f436a3f7500` |
