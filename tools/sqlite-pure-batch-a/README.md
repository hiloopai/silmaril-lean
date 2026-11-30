# SQLite 3.54.1 pure leaves, batch A

The batch covers `walNextHash`, `walHash`, `pwr10to2` and `pwr2to10` in
the two final x86-64 diagnostic shared objects from the candidate inventory.
GCC and Clang emit byte-identical bodies for each of these four symbols. Each
compiler has its own ELF digest, symbol-table entry, virtual address, file
offset and Lean theorem. The stock optimized profiles have no separately
retained symbols with these names, so this batch makes claims about the
diagnostic symbol entries only. [Candidate inventory #5510](https://github.com/hiloopai/silmaril-lean/pull/5510)

## C contract

The specification assumes 32-bit two's-complement `int`, 32-bit `u32`, and
arithmetic right shift of signed integers. All inputs are the low word of
RDI, interpreted according to the source type. The WAL constants are
`HASHTABLE_NPAGE = 4096`, `HASHTABLE_NSLOT = 8192` and
`HASHTABLE_HASH_1 = 383`.

| Name | Input domain | Signed `int` result |
| --- | --- | --- |
| `walNextHash` | Signed `iPriorHash < INT_MAX` | `(iPriorHash + 1) mod 8192` |
| `walHash` | Unsigned `iPage > 0`, retaining the source assertion | `(iPage * 383) mod 8192` |
| `pwr10to2` | Signed `p` with `p * 108853` in `[-2^31, 2^31)` | `floor(p * 108853 / 32768)` |
| `pwr2to10` | Signed `p` with `p * 78913` in `[-2^31, 2^31)` | `floor(p * 78913 / 262144)` |

The unsigned product wraps modulo `2^32`, which is a multiple of the final
hash modulus. Signed overflow is outside the C domain. The exponent results
are the integer expressions used by SQLite's approximation. Lean proves
the signed and unsigned interpretations of the low-word arithmetic against
these formulas. [Pinned source and coordinates](../../scripts/sqlite-pure-batch-a/receipts.json) · [C model](../../Silmaril/X86/PureLeaf/SqliteBatchA/Defs.lean) · [Arithmetic and lowering proofs](../../Silmaril/Proofs/X86/PureLeaf/SqliteBatchA/Sound.lean)

## Modeled SysV AMD64 state

`Admissible` requires the exact body fetchable at the linked entry plus load
bias, with RIP at that entry and the body in the lower canonical range.
The entry RSP is 8 modulo 16 and its eight-byte little-endian return slot
is backed and readable. The slot and return address are also in the lower
canonical range. Apart from those conditions and the C input domain, the
theorem leaves entry registers, flags, FS base and memory unconstrained.

`Correct` gives three fetched Open9 steps to the first SysV return. Two
register-only instructions produce the result and the near RET pops the
return word into RIP. The result in EAX is zero-extended to RAX. The theorem
gives RSP plus eight, the body-specific modeled flags, identical memory
and FS base, and equality of every other modeled general-purpose register.
Instruction fetch and the stack read are modeled operations. Hardware
execution, OS loader behavior and inlined copies are outside this scope.
[Contract and admitted state](../../Silmaril/X86/PureLeaf/SqliteBatchA/Defs.lean) · [Pinned theorem instances](../../Silmaril/X86/PureLeaf/SqliteBatchA/Receipts.lean) · [Open9 machine](../../Silmaril/X86/Open9/Defs.lean)

## Host provenance and ledger import

[`receipts.json`](../../scripts/sqlite-pure-batch-a/receipts.json) uses schema `sqlite-pure-batch-a/v1`.
Join `rows[].profile` to `profiles` to get the SQLite 3.54.1 final ELF
digest, compiler and path relative to the fixture build directory. The row
key is `(profile, symbol)`. Each row gives the SysV ABI tag, section and
symbol table indices, zero-bias entry virtual address, file offset, size,
body hex, body SHA-256 and fully qualified Lean theorem. `size` is the
full symbol size, through the near RET.

The host driver checks the entire ELF SHA-256 before parsing it, resolves
the unique defined static function by name, checks agreement of its section
and executable file mapping, and rejects text relocations or any relocation
write overlapping the symbol. It checks the full extent and bytes against
the receipt and compares the resulting Lean module with the committed one.
ELF identity and file provenance are host checks. Lean checks exact decode,
instruction effects, termination and the state frame from admissible
modeled entry states. [Strict host driver](../../scripts/sqlite-pure-batch-a/check.py) · [Shared ELF reader](../sqlite-leaf-bundle/elf.py)

## Replay

From the repository root, use the pinned Lean toolchain, Python 3.11 or newer,
and GNU binutils. Given the two existing candidate-inventory builds at
`<matrix>/no-inline/gcc.so` and `<matrix>/no-inline/clang-19.so`, run:

```sh
python3 -IB scripts/sqlite-pure-batch-a/check.py --matrix-dir <matrix>
```

To rebuild them, follow the pinned Linux x86-64 tool and package recipe from
the inventory. The replay below also compares instruction boundaries using
GNU and LLVM objdump. [Matrix recipe and dependencies](../sqlite-pure-fixture/README.md)

```sh
scratch=$(mktemp -d)
git fetch origin a29561a4a16ee37a98e569412a4b8ede52e47793
python3 -B tools/sqlite-pure-fixture/replay.py --llvm llvm-objdump-19 \
  "$scratch/build" "$scratch/inventory"
python3 -IB scripts/sqlite-pure-batch-a/check.py --matrix-dir "$scratch/build"
make check CHECK_TARGETS=+Silmaril.X86.PureLeaf.SqliteBatchA.Receipts
```

The batch driver builds with `--wfail`, replays all four batch modules
through the kernel, and audits the axioms of each of the eight theorems.
The host rejects swapped compiler profiles and a mutated instruction byte
in each ELF. Lean rejects an altered LEA displacement, the sibling exponent
body, a trailing byte, the Microsoft ABI, a nonzero entry offset and a
relocation. The compiled receipt module includes the Lean rejection checks.
