# Checking SQLite x86-64 buffer leaves

The checker proves a big-endian four-byte load and store over Silmaril's
sequential `X86.Ext` machine. It checks either a whole function through near RET
or a region that falls through after the two data-path instructions. The compiler and disassembler are outside the proof. [Machine
contract](../../Silmaril/X86/BufferLeaf/Defs.lean) · [ELF checker](../../Silmaril/Elf/BufferLeaf/Thms.lean)

| SQLite 3.54.1 ELF | SHA-256 | Result |
| --- | --- | --- |
| Pinned GCC `-O2` | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` | The static symbol table has no standalone entry for either name |
| Pinned GCC `-Og` | `2b814a220b3efbee1e00954ff6dc8e932e49297aeca0b9edce95d7bc5d7517a6` | Both entries verified |
| Pinned GCC `-O0` | `0b067388f3f4f5c644dbebd9b832ec18b16fcfa0e857b0b7fa558fb3549bd4f4` | `sqlite3Get4byte` layout checked and its 24-byte frame-using body rejected |
| Clang 19 `-O2 -fno-inline` | `e5493c5b92878fda924f3ef0c2fb9b10c19941aa2721f887388857e7894035b4` | Both entries verified by the optional replay |

| Rule | Full bytes | GCC `-Og` symbol index / ELF VA | Clang symbol index / ELF VA |
| --- | --- | --- | --- |
| `get4`, `sqlite3Get4byte` | `8b 07 0f c8 c3` | 1294 / `0x29c41` | 204 / `0x227f0` |
| `put4`, `sqlite3Put4byte` | `0f ce 89 37 c3` | 1288 / `0x299bb` | 209 / `0x22d10` |

The GCC `-O0` bodies of both functions have separate
[pinned spill contracts](x86-framed-leaf.md#pinned-spill-bodies).

The GCC `-O1` and Clang `-O0` artifacts from the pinned matrix generator also
have named bodies. Local builds reproduced the generator's recorded SHA-256
values `9d40fe473528c715f72c32bec30b58ef70dd47d9b7f868f1809dfe22999e5021`
and `6fa7ae4e8a2c4bfa41e95d958dd5715ed455d1cff239afc7def0dd0b167c573c`,
respectively. GCC `-O1` uses `memcpy@plt` in both functions and falls outside
the leaf recipes. The checked Clang variant uses the same amalgamation,
target, defines, and linker options as the matrix, with `-fno-inline` and
with the compiler's built-in substitutions enabled. [Matrix generator][matrix generator]

## Contract and proof boundary

- RDI points to four consecutive live bytes. The get rule requires all four
  to be readable and backed. The put rule takes the low 32 bits of RSI and
  requires all four destination bytes to be writable. The destination is
  disjoint from the checked code and, for the returning function, the live
  eight-byte return slot. The
  model checks each byte of the span and permits unaligned ordinary MOV and
  RET accesses. This is a sequential model without hardware alignment checks
  or concurrency guarantees.
- A returning function takes a backed, readable eight-byte slot at RSP holding the
  return address in little-endian order. The contract bounds the stack
  increment and proves the resulting RIP and RSP. It ends at the return,
  before executing an instruction at the saved address. The inlined region
  reaches `entry + 4` with RSP unchanged and has no return-slot premise or
  access.
- The returning get performs one four-byte data read and one eight-byte RET read.
  It returns the big-endian word in the low 32 bits of RAX and clears its
  upper bits. Memory and mappings are unchanged. The returning put performs one
  four-byte store and one eight-byte RET read. It writes the four big-endian
  bytes, preserves every byte outside that span and all mapping metadata, and
  leaves RSI holding the zero-extended swapped word. The complete state
  equality preserves the remaining registers, flags and FS base, apart from
  the stated RIP and RSP changes. The data trace excludes the fetch-window
  probes internal to `Ext.fetch`. The checked instruction prefixes suffice
  for decoding regardless of the bytes beyond the body. [Machine proof](../../Silmaril/Proofs/X86/BufferLeaf/Sound.lean)

The reused proof runs the decoded MOV and BSWAP step lemmas on the exact
instruction slices and adds the checked RET step for a returning object.
Every ELF fixture independently checks the local `STT_FUNC` record, its name, address and size, and the bytes
mapped by an executable, nonwritable, file-backed PT_LOAD. The checker uses
`include_bytes` and the sound kernel-bytes reader, with digest checks in the
replay script. The corpus proof checks bias zero and, separately, that the eagerly applied
modeled RELA and JMPREL writes miss the read-only segments. The Clang replay
checks the same relocation scope. `Layout.bindObject` takes an admissible load
bias and an `ElfBind.RoLoaded` mapping. The existing
`Exe.roLoaded_of_exeLoaded` theorem can supply that mapping from the modeled
loader and the relocation fact. [Loader bridge](../../Silmaril/Elf/Exe/Thms.lean) [Corpus proofs](../../Silmaril/Elf/Corpus/SqliteBufferLeaves/Thms.lean)

## Replay and use

Run the replay from the repository root with the pinned Lean toolchain and GNU binutils.

```sh
examples/sqlite-buffer-leaves/replay.sh
examples/sqlite-buffer-leaves/replay.sh --clang
```

The second command rebuilds the checked Clang variant from the corpus
amalgamation. The exact hash was reproduced on Debian 13 with package
versions `clang-19 1:19.1.7-3+b1`, `binutils 2.44-3`,
`libc6-dev 2.41-12+deb13u5` and `libgcc-14-dev 14.2.0-19`.
The replay stores build files under
`.lake/sqlite-buffer-leaves/`. The first command verifies file digests, checks
the `-O2` symbol absence with `readelf`, and builds the Lean corpus proofs,
negative cases, and transitive axiom audit with `--wfail`. The negative cases
include a mutated BSWAP byte, a shifted entry, a wrong rule, and the real GCC
`-O0` function. [Replay script](../../examples/sqlite-buffer-leaves/replay.sh) ·
[Clang proof](../../examples/sqlite-buffer-leaves/ClangReplay.lean)

Downstream code uses `Silmaril.X86.BufferLeaf.Object`. It contains the final
bytes, their entry offset relative to the supplied code anchor, and a RET or
fallthrough boundary. The complete span starts at that offset. A closed
fallthrough example needs only the machine header.

```lean
open Silmaril.X86.BufferLeaf

example :
    ObjectCorrect .get4 ⟨[0x8b, 0x07, 0x0f, 0xc8], 0x20, .fallthrough⟩ :=
  checkObject_sound (by decide +kernel)
```

Applying the proof uses `Object.BoundAt` to bind the exact final bytes in
executable memory at the nonwrapping entry. The object has no file identity,
ELF symbol or relocation table. Both recipes have only register-relative
operands. Upstream code that applies a relocation can supply the resulting
bytes with a binding proof. ELF replay builds the object with `Function.toObject`
and checks the independent `Layout` evidence. `Elf.BufferLeaf.check_sound`
combines those checks for the end-to-end fixture, and `Verified.execute`
connects the fixture to the runtime mapping. [Object checks](../../Silmaril/X86/BufferLeaf/Checks.lean)

The optional IR describes the four-byte data path with byte loads, little-endian
loads and stores, shifts, OR and BSWAP. Add `exact IR.recipe_sound rule` to
certify the selected recipe's data result, or `exact IR.shiftOrGet_sound` for
the normalized load/shift/OR form. These are symbolic bit-vector equalities.
The ELF and machine checks still discharge layout, permission, control-flow
and frame obligations. Dispatch uses the typed `Rule` and the exact encodings for the declared boundary. [IR proofs](../../Silmaril/X86/BufferLeaf/IR/Thms.lean)

[matrix generator]: https://github.com/hiloopai/silmaril-lean/tree/a29561a4a16ee37a98e569412a4b8ede52e47793/reports/sqlite/elf-comparison
