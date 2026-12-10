# ELF C ABI parsing foundation, record adapters, and file header adapters

This document describes the shared fixed-width byte reader and the additive
adapter entrypoints connecting it to the shipped ELF64 C ABI record codecs and
the 64-byte ELF64 main file header (`Elf64_Ehdr`).

The public Lean entry points are

* [`Silmaril.Elf.CAbi.Parsing.Defs`](../../../Silmaril/Elf/CAbi/Parsing/Defs.lean)
  for the `Decoder` core, total/scalar/refinement/composition combinators, and
  multi-source adapters.
* [`Silmaril.Elf.CAbi.Parsing.Thms`](../../../Silmaril/Elf/CAbi/Parsing/Thms.lean)
  for exact-width, prefix, totality, refinement, composition, and
  memory-consumption laws.
* [`Silmaril.Elf.CAbi.Parsing.Tests`](../../../Silmaril/Elf/CAbi/Parsing/Tests.lean)
  for kernel-reduced core reader examples.
* [`Silmaril.Elf.CAbi.Adapters.Defs`](../../../Silmaril/Elf/CAbi/Adapters/Defs.lean)
  for the concrete ELF64 C ABI record adapters (`elf64Sym`, `elf64Rel`,
  `elf64Rela`, `elf64Nhdr`) and the separate generic symbol profile
  (`GenericSymbolProfile`, `elf64SymGeneric`).
* [`Silmaril.Elf.CAbi.Adapters.Thms`](../../../Silmaril/Elf/CAbi/Adapters/Thms.lean)
  for proved totality of the raw record decoders and agreement with
  `Silmaril.Elf.CAbi.Records`.
* [`Silmaril.Elf.CAbi.Adapters.Tests`](../../../Silmaril/Elf/CAbi/Adapters/Tests.lean)
  for exact, prefix/suffix, `Process.Memory`, and malformed-profile record examples.
* [`Silmaril.Elf.CAbi.Adapters.Header.Defs`](../../../Silmaril/Elf/CAbi/Adapters/Header/Defs.lean)
  for the 64-byte ELF64 file header raw decoder (`elf64Ehdr`), the reusable
  `validateX86_64` projection, compatible Linux/GNU machine profiles
  (`LinuxGnuMachineProfile`, `StrictX86_64Profile`), and refined decoders
  (`elf64EhdrX86_64`, `elf64EhdrLinuxGnu`).
* [`Silmaril.Elf.CAbi.Adapters.Header.Thms`](../../../Silmaril/Elf/CAbi/Adapters/Header/Thms.lean)
  for totality, profile compatibility, exact-vs-prefix contrast, and proved
  agreement with `Silmaril.Elf.CAbi.Header.parseLE` and `parseStrict`.
* [`Silmaril.Elf.CAbi.Adapters.Header.Tests`](../../../Silmaril/Elf/CAbi/Adapters/Header/Tests.lean)
  for exact, prefix/suffix, `Process.Memory` (64 bytes consumed), malformed
  strict vs. raw-readable, and error-precedence header examples.
* [`Silmaril.Elf.CAbi.Adapters`](../../../Silmaril/Elf/CAbi/Adapters.lean)
  as the single combined entry point re-exporting both the record adapters and
  the file header adapters.

Build the foundation, record adapters, header adapters, combined entry point,
and tests with

```sh
lake build --wfail \
  +Silmaril.Elf.CAbi.Parsing.Defs \
  +Silmaril.Elf.CAbi.Parsing.Thms \
  +Silmaril.Elf.CAbi.Parsing.Tests \
  +Silmaril.Elf.CAbi.Adapters.Defs \
  +Silmaril.Elf.CAbi.Adapters.Thms \
  +Silmaril.Elf.CAbi.Adapters.Tests \
  +Silmaril.Elf.CAbi.Adapters.Header.Defs \
  +Silmaril.Elf.CAbi.Adapters.Header.Thms \
  +Silmaril.Elf.CAbi.Adapters.Header.Tests \
  +Silmaril.Elf.CAbi.Adapters
```

The source of truth for ELF field declarations, widths, and ordering is the ELF
generic ABI. The generic parsing core does not choose a concrete ELF profile;
profile checks are layered separately on top of total raw decoders.

## The fixed-width contract

`Decoder α` contains a natural `width` and a total function
`ByteVec width → Option α`. A decoder therefore performs two independent steps.

1. A source adapter establishes the exact byte width or a prefix boundary.
2. `decode` either returns a value or reports `Error.invalid` through `apply`.

### Total construction, composition, and separate profile validation

Raw fixed-width structs should never fail once their width is established. The
combinator API separates total raw decoding from profile validation:

* **Total construction:** `Decoder.total width f`, `Decoder.bytes width`,
  `Decoder.natLE width`, and the zero-copy little-endian scalar decoders
  `Decoder.u8`, `Decoder.u16LE`, `Decoder.u32LE`, `Decoder.u64LE`, and
  `Decoder.i64LE`. `Decoder.IsTotal d` witnesses that `d.decode bytes` is always
  `some`, so `d` never produces `Error.invalid` on exact-width or sufficient-prefix
  inputs (`IsTotal.apply_ne_invalid`, `IsTotal.exactVec_isOk`,
  `IsTotal.exactByteArray_isOk`, `IsTotal.decodePrefixByteArray_isOk`, etc.).
* **Total mapping and sequential composition:** `Decoder.map`, `Decoder.pair`,
  and `Decoder.seqWith`. `pair` splits a `ByteVec (d₁.width + d₂.width)` with
  direct `ByteVec.slice` calls (no list copies), preserves `IsTotal`
  (`IsTotal.pair`), and obeys `pair_decode_join`.
* **Profile validation:** `Decoder.map?`, `Decoder.guard`, and `Decoder.refine`.
  `d.refine P` validates a decidable profile predicate `P : α → Prop` and returns
  `Decoder { value : α // P value }`. Because framing runs before `decode`,
  length errors (`Error.tooShort`, `Error.tooLong`) always take precedence over
  profile rejection (`Error.invalid`).

### Source adapters and zero-copy paths

The four exact adapters accept the repository's four byte forms:

* `exactList` accepts `List UInt8`.
* `exactByteArray` accepts `ByteArray`.
* `exactPacked` accepts `PackedBytes`.
* `exactVec` accepts `ByteVec n`.

Exact adapters return `Error.tooShort`, `Error.tooLong`, or `Error.invalid`.
`ByteVec` and `PackedBytes` adapters use dependent width casts (`ByteVec.castWidth`)
and slices (`ByteVec.slice`), so their paths never copy through a `List`.

The prefix adapters are `decodePrefixList`, `decodePrefixByteArray`,
`decodePrefixPacked`, and `decodePrefixVec`. Each consumes exactly `width` bytes
and returns the decoded value with the untouched remainder.

* `decodePrefixByteArray` checks `d.width ≤ input.size`, extracts only the
  `d.width`-byte prefix via `input.extract 0 d.width` for `ByteVec.ofByteArray`,
  and defers extracting the suffix `input.extract d.width input.size` until
  `d.decode` succeeds. It never converts the full `ByteArray` to a `List`.
* `decodePrefixByteArray_eq_decodePrefixList`, `decodePrefixVec_eq_decodePrefixList`,
  and `decodePrefixPacked_eq_decodePrefixList` prove agreement across sources
  while preserving observable error precedence.

## Memory reads

`readMemory` reads from `Silmaril.Process.Memory` with its `.read` permission
and non-wrapping bounded span check. A failed permission, missing backing byte,
or out-of-bounds span returns `Error.memoryUnavailable`. A successful result is
`(value, width)`, and `readMemory_consumes` proves that the reported consumed
size is exactly the decoder width.

## Concrete ELF64 C ABI record adapters

[`Silmaril.Elf.CAbi.Adapters.Defs`](../../../Silmaril/Elf/CAbi/Adapters/Defs.lean)
connects all four shipped fixed-width records from
`Silmaril.Elf.CAbi.Records`:

* `elf64Sym` (`Elf64_Sym`, 24 bytes)
* `elf64Rel` (`Elf64_Rel`, 16 bytes)
* `elf64Rela` (`Elf64_Rela`, 24 bytes)
* `elf64Nhdr` (`Elf64_Nhdr`, 12 bytes)

### Bridge boundary

`Silmaril.Elf.CAbi.Records` decodes from `Silmaril.KBytes` using little-endian
bit shifts on packed leaves. Rather than duplicating the field layout decoders
directly over `ByteVec`, `Adapters.Defs` bridges `ByteVec n` to `KBytes` via
`toKBytes bytes := KBytes.leaf n bytes.toNat`. This keeps:

* **Zero logic duplication:** field offsets and integer conversions remain owned
  by `Silmaril.Elf.CAbi.Records`.
* **Zero list copies on `ByteVec`/`PackedBytes`:** `KBytes.leaf n bytes.toNat`
  wraps the `BitVec` natural payload in O(1).
* **Proved totality and agreement:** `elf64Sym_isTotal`, `elf64Rel_isTotal`,
  `elf64Rela_isTotal`, and `elf64Nhdr_isTotal` prove all four raw decoders are
  total on exact-width `ByteVec` inputs, and `elf64*_decode_eq_kbytes` prove
  agreement with `Silmaril.Elf.CAbi.Records.*.decode` on any well-formed `KBytes`
  holding the same bytes.

### Separate profile validation (`elf64SymGeneric`)

`GenericSymbolProfile` checks that `st_info` has a known generic ABI
`SymbolBinding` and `SymbolType`, `st_other` has a known `SymbolVisibility`, and
the reserved upper six bits of `st_other` are zero. `elf64SymGeneric` layers
this predicate on top of `elf64Sym` via `Decoder.refine`. Unknown or
processor-specific symbol bytes still decode under `elf64Sym` (preserving raw
bits) and are rejected with `Error.invalid` only by `elf64SymGeneric`.

## ELF64 main file header adapters (`Elf64_Ehdr`)

[`Silmaril.Elf.CAbi.Adapters.Header.Defs`](../../../Silmaril/Elf/CAbi/Adapters/Header/Defs.lean)
connects the 64-byte ELF64 file header in `Silmaril.Elf.CAbi.Header` to the
fixed-width `Decoder` framework without modifying `Silmaril/Elf/CAbi/Header/*`.

### Raw 64-byte decoder (`elf64Ehdr`)

`elf64Ehdr` is constructed with `Decoder.total Header.headerSize decodeRawEhdr`.
Each field of `EIdent` and `Elf64_Ehdr` is read directly from `ByteVec 64` via
`ByteVec.slice` (`BitVec.extractLsb'`), keeping the `ByteVec` and `PackedBytes`
paths free of list copies. Because `elf64Ehdr` is total (`elf64Ehdr_isTotal`),
any 64-byte input decodes to a `Header.RawEhdr` preserving raw identification,
ABI, and machine bits, even when ELF magic or profile fields are malformed.

### Single validation policy and compatible profiles

Profile checks are layered separately on top of `elf64Ehdr`, reusing
`Header.HasMagic`, `Header.HasClassDataVersion`, `Header.HasLinuxAbi`, and
`Header.IsX86_64` directly so no hidden policy is forked:

* `validateX86_64 : RawEhdr → Option X86_64Ehdr` is the single reusable
  projection into the shipped nested proof subtype `Header.X86_64Ehdr`.
  `parseStrict_eq_bind_validateX86_64` records that
  `Header.parseStrict bs = (Header.parseLE bs).bind validateX86_64` by `rfl`.
* `elf64EhdrX86_64 := elf64Ehdr.map? validateX86_64` applies `validateX86_64`
  after framing, so truncation (`Error.tooShort`) and extra bytes
  (`Error.tooLong`) always take precedence over profile rejection
  (`Error.invalid`).
* `LinuxGnuMachineProfile machine` and its `EM_X86_64` specialization
  `StrictX86_64Profile` expose the same Linux/GNU header profile parameterized
  by `e_machine`, with `elf64EhdrLinuxGnu machine := elf64Ehdr.refine (LinuxGnuMachineProfile machine)`.
  `elf64EhdrX86_64_compatible_with_linuxGnu` proves that `elf64EhdrX86_64` and
  `elf64EhdrLinuxGnu EM_X86_64` agree on every 64-byte input.

### Agreement with `Header.parseLE` / `parseStrict` and exact vs. prefix semantics

`Header.parseLE` and `Header.parseStrict` check `64 ≤ bytes.size` and ignore
trailing bytes, so they have **prefix-like** semantics that discard the suffix.
[`Silmaril.Elf.CAbi.Adapters.Header.Thms`](../../../Silmaril/Elf/CAbi/Adapters/Header/Thms.lean)
proves general agreement on explicit source and width conditions:

* **Prefix `ByteArray` (any size):** `elf64Ehdr_decodePrefixByteArray_toOption_fst`
  and `elf64EhdrX86_64_decodePrefixByteArray_toOption_fst` prove that dropping
  the error/suffix matches `Header.parseLE` and `Header.parseStrict` for every
  `ByteArray`, while `elf64Ehdr_decodePrefixByteArray_of_ge` and
  `elf64EhdrX86_64_decodePrefixByteArray_eq_ok_iff` preserve the untouched
  suffix `bs.extract 64 bs.size` when `64 ≤ bs.size`.
* **Exact `ByteVec 64` and exact 64-byte `ByteArray`:**
  `elf64Ehdr_decode_eq_parseLE`, `elf64EhdrX86_64_decode_eq_parseStrict`,
  `elf64Ehdr_exactByteArray_toOption_of_size`, and
  `elf64EhdrX86_64_exactByteArray_toOption_of_size` prove agreement whenever
  `bs.size = 64`.
* **Explicit exact-vs-prefix contrast:**
  `elf64Ehdr_exactByteArray_tooLong_while_parseLE_isSome` proves that whenever
  `64 < bs.size`, `elf64Ehdr.exactByteArray bs = .error (.tooLong bs.size 64)`
  while `(Header.parseLE bs).isSome = true`.

### Scope limit

`elf64Ehdr`, `elf64EhdrX86_64`, and `elf64EhdrLinuxGnu` model only the 64-byte
ELF64 main file header and its identification / Linux-GNU / machine profile.
They do not inspect program or section header table bounds, file sizes, or
table contents, and do not establish general ELF file validity.

## Notes for a future fixed-width C struct macro

No generalized macro is introduced here, but a future macro deriving fixed-width
C ABI codecs can directly reuse:

* The scalar total decoders (`Decoder.u8`, `u16LE`, `u32LE`, `u64LE`, `i64LE`),
  `Decoder.bytes width` for raw byte arrays, and fixed-offset `ByteVec.slice`
  field readers (`readEhdrByte`, `readEhdrHalf`, `readEhdrWord`, `readEhdrWide`)
  for direct `BitVec` fields without list copies.
* `Decoder.pair` / `Decoder.seqWith` and `Decoder.map` for field sequencing
  without list copies, together with `IsTotal.pair` / `IsTotal.map` for automatic
  totality proofs and `pair_decode_join` for encode/decode roundtrip proofs.
* `Decoder.refine` and single reusable `validate` projections (`Decoder.map?`)
  for optional profile predicates separate from raw struct decoding.
* The `KBytes.leaf n bytes.toNat` bridge pattern whenever a struct already has a
  `KBytes` decoder that should not be duplicated.

References

* [ELF object file format, `elf(5)`](https://man7.org/linux/man-pages/man5/elf.5.html)
* [System V ABI, ELF header](https://gabi.xinuos.com/elf/02-eheader.html)
* [System V ABI, AMD64 supplement](https://gitlab.com/x86-psABIs/x86-64-ABI/-/raw/master/x86-64-ABI/abi.pdf)
* [ISO C17 draft N2176, object representations and integer types](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n2176.pdf)
