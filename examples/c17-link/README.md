# C17 translation-unit link

`caller.c` calls the external `int provide(void)` and its own static `helper`.
`provider.c` defines `provide` and a different static `helper`. The unused
prototype in the caller supplies no link obligation. `mismatch.c` is a negative
source-only control with an ABI-incompatible `long provide(void)`.

[C projection and link](../../Silmaril/Cerberus/Link/Thms.lean) ·
[Object receipt](../../Silmaril/Elf/Link/C17/Defs.lean) ·
[Lean checks](../../Silmaril/Proofs/Elf/Link/C17/Checks.lean) ·
[Artifact hashes](SHA256SUMS)

## Checked claim

The adapter projects Cerberus Cabs, reusing its C integer types. The admitted
syntax has one file-scope entry per function name, an explicit `(void)` parameter
list, an `int` or `long` result under SysV AMD64 LP64, and single-return bodies
built from integer literals, addition and direct zero-argument calls. Each call
must see a declaration or definition in its own unit. The restricted syntax and
name check make `(unit, spelling)` sufficient for internal identity. Unit IDs
identify input occurrences and must be distinct. External keys use the bare
name, with the ABI checked separately by the strong-link policy. The linked
inventory retains the checked obligations. Lean checks the matching pair and
rejects the missing-provider, different-type and duplicate-external cases.

The kernel checks the projection of the Cabs fixture ASTs, the parse of both
pinned ET_REL byte sequences, and the agreement of the objects' function symbols
and undefined relocatable references with the projected rows. A runtime check
parses the pinned C sources with the Cerberus frontend, compares the full row
inventories to the kernel-checked projections and checks the object files against
the embedded bytes. The matched and mismatched C providers have the same symbol
interface in this model, so the C-side ABI check is necessary. The linked
section witness places the two text sections at `0x1000` and `0x1040`. The
caller's `R_X86_64_PLT32` entry at `0x1009`, with addend `-4`, resolves to
`provide` at `0x1040` and writes `33 00 00 00`. The generic forth and lifting claims are over these pinned
input associations and this placed output.

The compilation association comes from the recorded Clang invocation. ELF
symbol entries carry no C signature. Lean establishes finite source and object
interface agreement and the relocation result. Compilation correctness, body
semantics, final ELF construction, dynamic interposition, and full C linkage
(including tentative, inline and weak definitions) are outside the claim.
[C17 draft, §§6.2.2, 6.2.7, 6.7.6.3, 6.9](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2176.pdf) ·
[System V AMD64 ABI](https://gitlab.com/x86-psABIs/x86-64-ABI)

## Reproduce

The objects were produced by Debian Clang 19.1.7 (`1:19.1.7-3+b1`), targeting
`x86_64-unknown-linux-gnu`. The compiler executable SHA-256 is
`0a3c55936ac43954fbe4914e6e73b577ca9e35e75d89ef13d3e28c187f41ca1a`.
[Debian package snapshot](https://snapshot.debian.org/package/llvm-toolchain-19/1%3A19.1.7-3%2Bb1/)

Run these commands in this directory. ELF records the basename passed to Clang.

```sh
for unit in caller provider; do
  clang-19 --target=x86_64-unknown-linux-gnu -std=c17 -pedantic-errors \
    -Wall -Wextra -Werror -O0 -fno-pic -fno-pie -fno-unwind-tables \
    -fno-asynchronous-unwind-tables -fno-addrsig -fno-ident \
    -c "$unit.c" -o "$unit.o"
done
clang-19 --target=x86_64-unknown-linux-gnu -std=c17 -pedantic-errors \
  -Wall -Wextra -Werror -fsyntax-only mismatch.c
sha256sum --check SHA256SUMS
llvm-readelf-19 --symbols --relocations caller.o provider.o
```

Run the proof checks at the repository root.

```sh
make check CHECK_TARGETS='+Silmaril.Proofs.Elf.Link.C17.Checks'
for mod in Silmaril.Cerberus.Link.Defs Silmaril.Proofs.Cerberus.Link.Basic \
  Silmaril.Cerberus.Link.Thms Silmaril.Elf.Link.C17.Defs \
  Silmaril.Proofs.Elf.Link.C17.Checks; do
  LEAN_NUM_THREADS=1 SILMARIL_REPLAY_MODULE="$mod" \
    lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean || exit
done
```
