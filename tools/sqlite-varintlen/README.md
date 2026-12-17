# SQLite 3.54.1 diagnostic sqlite3VarintLen

The two final linked x86-64 shared objects from the [#5510 fixture][fixture]
each retain one local `STT_FUNC` named `sqlite3VarintLen`. The replay checks
the full ELF hash, static symbol-table row, executable file-backed extent,
and relocation exclusion. GNU and LLVM objdump must agree on every byte and
instruction boundary. The replay checks that no other function row shares
the entry address or body bytes in either image. The [#6037 certificate][get]
covers the separate buffer decoder `sqlite3GetVarint`. The fixture's eight
stock images have no exact `sqlite3VarintLen` symbol. [Per-image receipts][receipts]

| Diagnostic ELF | Entry VA and file offset | Static symbol | Size | Loop head offset | Maximum retirements including RET |
| --- | ---: | ---: | ---: | ---: | ---: |
| GCC 14.2.0, `-O2 -fno-inline` | `0xf130` | 101 | 33 | 16 | 32 |
| Clang 19.1.7, `-O2 -fno-inline` | `0x39650` | 978 | 51 | 32 | 51 |

GCC shifts RDI, tests the shift's zero flag and increments EAX on the
nonzero path. Its two exit paths reach separate RETs. Clang first compares
RDI against 128. Its loop shifts RCX, increments EAX, compares the old RDI
against 16383, then copies RCX to RDI. The unsigned `JA` continues exactly
when the shifted value still has at least eight bits. The listings include
all alignment bytes, including one 15-byte NOP in Clang and unreachable
padding between the GCC RETs. The normalized streams drop NOPs and express
branch destinations as instruction ordinals. Both the bytes and the
normalized streams differ. The proofs share a rank rule and the arithmetic
result for both streams. [Listings][syntax] · [Execution proof][machine]

## Source and result

The [pinned amalgamation][c] declares a `u64` formal and a signed `int`
counter starting at 1. Each test shifts the formal right by 7 and assigns it
back before comparing with zero. Each nonzero quotient increments the
counter. Both pinned preprocessors define `NDEBUG=1`, leave `SQLITE_DEBUG`
absent, and expand `assert(i<10)` into an inert void cast. The source
extractor compares the two preprocessed function definitions and typedefs,
then verifies the Clang typed projection in both the original and expanded
translation. It checks declaration references, promotion types, the
condition assignment, the increment and the returned binding. It accepts
this structured shift-counter form with literal initializer and shift
and an inert body. The general scalar source extractor lowers acyclic
bodies and has no mutable loop state or condition-assignment nodes.
[Source extractor and pins][extract] · [Generated contract][generated]

The helper returns 1 for zero, and 10 exactly for inputs with bit 63 set.
The encoder `putVarint64` has a ninth-byte rule. Its top-byte mask takes the
nine-byte path at `2^56` and above, with eight payload bits in the final
byte. The cap lemma relates that threshold to the helper count capped at
nine. The typed execution certificate covers the helper. [Encoder C][encoder] ·
[Source theorems][source-theorems]

Lean executes the projected loop using the C0 u64 shift and checked signed
i32 addition and proves that ten tests suffice for every representable u64.
The rank counts remaining nonzero shifts, with the bound derived from
division by powers of 128. For the machine loops, the counter and remaining
shifts sum to the original result. The Clang invariant also establishes
equality of RDI and RCX at the loop head. The retirement budget decreases
whenever the branch goes back to the head. The listing gate decodes the
whole symbol, checks the register-write set, all branch and fallthrough
boundaries, and a single conditional back edge. The proof provides flags
and progress for each path through that syntax. [Admission and rank rule][loop] ·
[Typed and machine agreement][agreement]

The machine theorems begin with the library mapped at a caller-supplied
load bias and a readable, aligned SysV return slot containing a
lower-canonical address. They observe zero-extended i32 in RAX, preservation
of FS base and all GPRs outside RAX/RDI for GCC and RAX/RDI/RCX for Clang
before RET. The first RET is the sole data access and reads eight bytes
from entry RSP. It advances RSP by eight, sets RIP from the slot, and leaves
memory unchanged. The files, compiler profiles, and Clang AST projection
are host-side evidence. Lean checks the typed scalar execution and the
Open9 trace from the corresponding input and exact byte slices. [Contract][syntax]

`vdbeSorterTreeDepth` is a separate linked candidate. Its `int nPMA` is
sign-extended to i64. Zero, negative values and values through 16 give
depth zero. Any signed i32 above 16 reaches the limit within seven
multiplications by 16, with the limit at most `2^32`. Both linked streams
use signed comparisons and a left-shifting limit. A certificate for those
streams needs a signed-input projection and a separate invariant for
that increasing limit. This receipt set covers `sqlite3VarintLen`.
[Sorter C][sorter]

## Replay

Use the Debian x86-64 packages in the [fixture toolchain][fixture] and the
repository's pinned Lean toolchain.

```sh
scratch=$(mktemp -d)
git fetch origin 44cd86269f54efd2f34fc014b0ca02d03bee5c31
git fetch origin a29561a4a16ee37a98e569412a4b8ede52e47793
python3 -B tools/sqlite-pure-fixture/replay.py --llvm llvm-objdump-19 \
  "$scratch/build" "$scratch/census"
python3 -I -B tools/sqlite-varintlen/replay.py "$scratch/build" "$scratch/verified"
```

The second command checks the ELF and source pins, runs the warning-strict
build, audits theorem axioms and invokes the kernel replay driver.
The probes include changed ELF bytes, swapped ELF hashes, a changed
diagnostic recipe, assertion-profile changes, a nonprogressing source projection, an altered shift byte, a branch into an
instruction, a missing scratch register and out-of-domain typed inputs.
`--lean-only` checks the committed slices and generated source and runs
in scoped `make check`.

[fixture]: ../sqlite-pure-fixture/README.md
[get]: https://github.com/hiloopai/silmaril-lean/pull/6037
[receipts]: records.json
[syntax]: ../../Silmaril/Elf/Corpus/SqliteVarintLen/Defs.lean
[machine]: ../../Silmaril/Proofs/Elf/Corpus/SqliteVarintLen/Execution.lean
[c]: ../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L38581-L38585
[extract]: source.py
[generated]: ../../Silmaril/Compiler/C/PureSpec/Sqlite/VarintLen/Generated.lean
[source-theorems]: ../../Silmaril/Compiler/C/PureSpec/Sqlite/VarintLen/Thms.lean
[encoder]: ../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L38422-L38435
[sorter]: ../../corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c#L108918-L108926
[loop]: ../../Silmaril/X86/PureLeaf/Loop/Thms.lean
[agreement]: SqliteVarintLenResults.lean
