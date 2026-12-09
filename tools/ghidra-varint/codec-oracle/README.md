# Independent Sail x86 execution of the short SQLite codec

The [public model](https://github.com/rems-project/sail-x86-from-acl2/tree/0c6c023dccc7c20d8d9dbfc481f01d9bb49d62bf/model)
fetches [codec.hex](../codec/codec.hex) from RIP 192 (put) or 272 (get).
SHA-256 of the 784 decoded bytes is
`160d859e26b32a4ae9ccad2024703abcbcb25391b0a8a1f2ba99cc16c58fed81`.
The [pinned build](https://github.com/hiloopai/silmaril-lean/tree/4bdb186908d2bbca526f429e9b798ff166cca0b0/tools/ghidra-varint/oracle)
identifies the model, Sail compiler and generated C and adapts the final
byte lookup to retain the original fetch or data tag.

## Concrete checkpoint

On Linux x86-64 with Git, curl, tar, GCC, GMP, zlib development headers
and Python 3, use a new external directory.

```sh
tools/ghidra-varint/codec-oracle/build.sh /tmp/codec-x86
tools/ghidra-varint/codec-oracle/replay.sh /tmp/codec-x86
```

The [adapter](run.c) separates the immutable instruction image from
ordinary mutable RAM. Both kinds of data access use the same RAM.
Addresses overlap numerically with the image. The low canonical
addresses are in an abstract application view. RDI is 16. RSI is the
word or result address 32. Entry RSP is 72, congruent to 8 modulo 16.
The disjoint stack slot holds the little-endian return PC 4096.
Execution stops after retiring C3 and checking RIP and RSP (80).

[Tests](test.py) check ordered byte accesses, all eight pop reads and
the whole final RAM. Public put takes 5 or 12 instructions. On two bytes
the branch at 205 goes to 216. The tail jump at 207 to helper entry 0
is outside this domain. Get takes 8 or 16 instructions, including
overlong pairs. The short paths leave the scratch area untouched.
Missing data or linkage and insufficient fuel are adapter rejections.
These tests and artifact hashes alone give no ISA soundness theorem.

## Relative theorem

The [theorem header](../../../Silmaril/Machine/Ghidra/Varint/CodecOracle/Thms.lean)
compares the actual checked p-code with the independent
[projected oracle](../../../Silmaril/Machine/Ghidra/Varint/CodecOracle/Defs.lean).
The kernel boundary on the oracle side is the reified specialization
of the Sail x86 dispatcher. The Sail compiler and interpretation of its
generated C into raw oracle rows remain outside the kernel. The
[compression certificate](certificate.py) checks the compact snapshot
against the full raw columns by kernel conversion. Neither a digest
nor a successful test run supplies a semantic premise.

After the external build, install pycparser 3.0 for Python 3.10+ and
use the repository's pinned Lean version.

```sh
tools/ghidra-varint/codec-oracle/extract.sh /tmp/codec-x86
cd tools/ghidra-varint
lake build --wfail +Silmaril.Machine.Ghidra.Varint.CodecOracle.Thms
lake env leanchecker --fresh Silmaril.Machine.Ghidra.Varint.CodecOracle.Thms
```
