# SQLite x86-64 leaf checker

The checker proves the exact final machine state of three SQLite 3.54.1
functions under `Silmaril.X86.Ext.step`. The per-function checker takes a
`FunctionObject` and a rule/contract request. The ELF fixtures separately check
where each object came from in both profiles.

| Profile | Full ELF SHA-256 | `sqlite3_libversion_number` | `sqlite3_threadsafe` | `sqlite3MemRoundup` |
| --- | --- | ---: | ---: | ---: |
| Corpus GCC `-O2` | `fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8` | `0x13820` | `0x13830` | `0xff10` |
| Matrix Clang 19.1.7 `-O2` | `9b61e3043068618f03016f856ac61f3ff2a5ecbf029864e6ab38934bf1804d37` | `0x21b50` | `0x21b60` | `0xf8a80` |

Addresses are ELF virtual addresses at zero load bias. The corpus compiler
emits standalone code for `sqlite3MemRoundup`. Its symbol table has no
standalone `sqlite3AbsInt32` or `sqlite3VarintLen` entry. The Clang matrix
artifact reproduces the digest recorded in the compiler comparison.
[Corpus ELF](../../corpus/elf/sqlite/x86_64/libsqlite3.so) ·
[Matrix generation and results at the pinned revision](https://github.com/hiloopai/silmaril-lean/tree/a29561a4a16ee37a98e569412a4b8ede52e47793/reports/sqlite/elf-comparison)

## Per-function API

Import `Silmaril.Elf.Corpus.SqliteLeaves.Thms` for the checker. A
`FunctionObject` carries the name, addressed region and bytes, entry offset
relative to the region, ABI, and relocation offsets. The body occupies the
remainder of the region from the entry. The supported leaves use SysV AMD64
and have empty relocation lists. Their exact instruction templates have no
external bindings. An explicit load bias resolves the region address when
applying the execution theorem.

`search` returns the approved rule/contract for a supported object. `check`
validates a proposed pair and returns the selected internal contract.
`function_returns` uses that result, executable body bytes at the resolved
entry, and a valid SysV call state. The smoke tests exercise a standalone
region with a nonzero entry offset and load bias.
[Checker API](../../Silmaril/Elf/Corpus/SqliteLeaves/Thms.lean) ·
[Function-only smoke checks](Checks.lean)

## ELF replay

Run from the root with the repository Lean toolchain, Bash and `sha256sum`.

```sh
tools/sqlite-leaf-check/check.sh
tools/sqlite-leaf-check/check.sh /path/to/clang-O2/libsqlite3.so
```

The script checks the complete SHA-256 of a temporary copy of each ELF before
Lean includes that same copy. Lean checks the ELF64 little-endian AMD64
shared-object header, page-aligned load bias, file and memory bounds of the
load segments, and unique RX segment covering each entry. It checks the
function name, type, binding, extent and address through the symbol and string
tables, and checks the executable section's translation to the same file
offset. The separate relocation check reads the linked objects' dynamic RELA
and PLT RELA tables. Both fixtures use supported eight-byte relocations whose
write spans are disjoint from every selected function. The extractor then
returns the function object and file offset, with proofs of the exact body
bytes across the full symbol extent. The SHA-256 computation runs in the
host tool. The relocation, section, segment, symbol, and instruction checks
run in the kernel over the included file bytes.
[ELF extraction and replay](../../Silmaril/Elf/Corpus/SqliteLeaves/Artifact/Thms.lean) ·
[Corpus theorems](../../Silmaril/Elf/Corpus/SqliteLeaves/Corpus/Thms.lean)

To reproduce the alternate profile on Debian 13 with Clang 19, GNU binutils
2.44, glibc 2.41 and Python 3, use the pinned matrix builder's
`compile_one` with the corpus amalgamation. Its published measurements list
the exact package versions. Run these commands from the repository root.

```sh
git fetch origin a29561a4a16ee37a98e569412a4b8ede52e47793
scratch=$(mktemp -d)
git show a29561a4a16ee37a98e569412a4b8ede52e47793:reports/sqlite/elf-comparison/build.py \
  > "$scratch/build.py"
mkdir -p "$scratch/matrix/source" "$scratch/bin"
ln -s "$(command -v clang-19)" "$scratch/bin/clang"
cp corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.{c,h} "$scratch/matrix/source/"
(cd "$scratch/matrix/source" &&
  sha256sum --check <<'PINS'
0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52  sqlite3.c
d6c84557261893439b341d2e6c35187ae3ea24fbfd843ad94616f72d89242b8c  sqlite3.h
PINS
)
PATH="$scratch/bin:$PATH" python3 - "$scratch" <<'PY'
from pathlib import Path
import runpy
import sys

root = Path(sys.argv[1]).resolve()
build = runpy.run_path(str(root / "build.py"))
build["compile_one"]("clang-O2", root / "matrix")
PY
tools/sqlite-leaf-check/check.sh "$scratch/matrix/clang-O2/libsqlite3.so"
```

## Checked effects

- The getters execute `mov eax, imm32; ret` and return 3054001 and 1,
  respectively. All six modeled arithmetic status flags are preserved.
- The rounding leaf executes `lea eax,[rdi+7]; and eax,-8; ret`. Bits
  31:0 of RDI supply the argument. For signed allocation sizes from 0 through
  2147483640 (INT_MAX − 7), `roundup8_toInt` proves the result is
  `8 * ((n + 7) / 8)` with integer division. The machine theorem also covers
  wrapping inputs as bitvectors. CF and OF are cleared, AF is undefined, and
  ZF, SF and PF are computed from the 32-bit result.
- All three zero-extend EAX into RAX. Each instruction before `ret` falls
  through and performs no data-memory access. The near return reads exactly the
  eight little-endian bytes at entry RSP, advances RSP by eight, and sets RIP to
  the popped address. The full final-state equation preserves every other
  general-purpose register, the FS base and the entire memory object. There
  are no memory writes, calls, syscalls or conditional branches.

`CallReady` requires SysV entry stack alignment (RSP modulo 16 is 8), a
nonwrapping pop in the lower canonical address range, and an eight-byte readable
and backed return slot containing the supplied lower canonical exit address.
`MappedFromFile` relates executable memory to the checked file bytes at the
entry address. The model covers a single sequential user-mode thread and its
six arithmetic flags. Kernel relocation and mapping behavior, system events,
CPU features such as CET, and whole-C-program equivalence are outside this
judgment. The execution proof derives the result from the decoded machine
instructions. [Machine semantics](../../Silmaril/X86/Ext/Machine.lean) ·
[Execution proof](../../Silmaril/Proofs/Elf/Corpus/SqliteLeaves/Run.lean)

## Matching and bitvector normalization

The optional ELF adapter accepts the four strings `artifactDigest`, `entryId`,
`ruleId`, and `contractId` from a provisional `silmaril/validation-map/v1` row.
It validates the digest and entry against the pinned fixture and passes only
the rule/contract request and function object to the checker. The fixtures
reject mismatched digest and entry claims. The object checks reject unknown
names, arbitrary rule names, incompatible flags contracts, altered bytes,
and unsupported ABI, entry offset and relocation metadata. The call-state
checks reject missing stack backing and incorrect return words.

The direct instruction template proves the two constant returns. For the
rounding leaf, the restricted decoder projects the LEA displacement and AND
mask into a bitvector expression. Kernel checks establish decoder
correspondence at the actual instruction boundaries. The symbolic execution
proof reduces the machine steps to that expression. Kernel evaluation checks
the constant mask, and bitwise normalization proves the shift-based specification
for every 32-bit input. A changed
displacement can still lift to an expression, so replay checks the approved
byte template independently of successful lifting.
[Smoke checks](Checks.lean) ·
[Public replay and normalization theorems](../../Silmaril/Elf/Corpus/SqliteLeaves/Thms.lean)
