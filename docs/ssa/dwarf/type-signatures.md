# Type-unit signatures and declarations

Use [Signatures.Defs](../../../Silmaril/Dwarf/Types/Signatures/Defs.lean)
and [Signatures.Thms](../../../Silmaril/Dwarf/Types/Signatures/Thms.lean)
in `Silmaril.Dwarf.Types.Signatures`. This opt-in checker reconstructs
a static type description and compares its digest with the producer's
eight-byte signature. [Info](info.md) owns decoding, string resolution
and reference domains. [Types](types.md) separately checks layout
against independent compiler facts. The graph indices, DIE offsets,
catalog identities and existing link APIs are unchanged.

The rules come from [DWARF 4](https://dwarfstd.org/doc/DWARF4.pdf)
§§5.5, 7.5.1.2, 7.27 and [DWARF 5](https://dwarfstd.org/doc/DWARF5.pdf)
§§3.1.4, 5.7, 7.5.1.3, 7.32. Appendix E.2.2 of each edition illustrates
the stream grammar. See the [errata inventory](errata.md) for the
source pins. Variants, including the §5.7.10 correction, are outside
this profile. The digest model follows
[RFC 1321 §3](https://www.rfc-editor.org/rfc/rfc1321#section-3).

## Select the check

Construct a `Context` with the original `Info.Context` and the profile
used for decoding. Supply consistent object identities, relocated
sections and the object byte order. Use the same catalog throughout.

| Operation | Successful result |
| --- | --- |
| `c.flatten t` | Description bytes for target `t`, independent of the advertised hash. |
| `c.compute t` | The eight digest octets interpreted in the reader's byte order. |
| `c.resolveType src ref` | Original destination or one checked declaration redirect. No hash comparison. |
| `c.verifyUnit u` | The unique primary of this unit matches its header offset and recomputed hash. |
| `c.verifyCatalog` | Every unit passes Info's structural checks, every reference resolves and every primary matches. Returns the original primary targets in catalog order. |
| `c.verifyLink src ref` | A direct or redirected destination among the verified primaries. |

For a declaration DIE, pass its owning unit ID and the unit-relative
reference to the declaration itself. Alternatively pass the actual type
reference from a source attribute. Use `verifyLink` before selecting the
returned target for ABI comparison. Its header still gives the original
signature and primary position. No catalog rewriting or implicit change
to the layout checker's resolution policy occurs.

A strict declaration requires a class, structure, union or enum tag, a
true `DW_AT_declaration` flag and `DW_AT_signature` in `DW_FORM_ref_sig8`.
Local layout overrides and children are excluded. The unique definition
must have the same tag and DWARF version, a constant byte size and no
declaration or redirect of its own. When the declaration has a name,
both the name bytes and the enclosing scope bytes must agree. With
`gccProxies := true`, a childless entry with **only** the signature
attribute may omit the flag. This producer convention is independent
of Info's optional `.gnuFlags` profile. Neither option is on by default.

An empty catalog has no primaries. An unsupported unrelated type unit
can prevent a catalog-wide check from succeeding. The checker validates
declaration compatibility on traversed redirects. It does not interpret
every unused declaration. Missing and ambiguous evidence, invalid
structure, unsupported encodings, exhausted traversal and mismatches
return errors. Low-level operations on individual targets assume the
caller has checked unit structure.

## Description profile

[Stream](../../../Silmaril/Dwarf/Types/Signatures/Stream.lean) defines
the accepted tags and exact attribute order. The profile covers base,
array, subrange, enum, subroutine, record, typedef, const, volatile,
restrict, pointer, reference, rvalue reference and pointer-to-member
types. It expands members, formal parameters, variadic markers and
enumerators. Named nested types and member functions of records
contribute their tag and name only.

* Scope includes named enclosing records and namespaces, outermost
  first. Each expanded entry contributes its tag, ordered attributes,
  children in DIE order and a terminating zero.
* `attributeOrder` is a subset of v4 §7.27 and v5 table 7.32. It
  includes legacy bit offsets only in v4, alignment only in v5, and
  data bit offsets in both. The enum-class and endianity positions
  follow the respective printed lists. Sibling links, declaration
  coordinates and descriptions are omitted. Other unlisted attributes
  on expanded entries fail.
* Supported scalar values use signed LEB128 constants, normalized flags,
  terminated string bytes or length-prefixed blocks. Fixed-width integer
  payloads retain Info's unsigned interpretation and must fit signed
  64 bits. [Wire](wire.md) supplies the checked writers.
* Only `DW_AT_type` and `DW_AT_containing_type` expand references.
  Start with the primary at index one. The first visit appends the
  target before expansion. A repeated visit emits its one-based
  index. Named indirect pointees use their scope and name instead.
  Identity is that of the resolved DIE, including its owning unit.

The default limit is 4,096 work items **per primary**. Supply a different
final `fuel` argument when needed. The limit counts entries, literal
chunks and reference expansions. It does not bound memory in bytes.
List scans and full target comparisons favor small catalogs.

## Guarantees and limits

`Context.flatten_sound`, `Context.flatten_complete` and `Derives.unique`
relate the bounded traversal to an unbounded grammar with indexed
back-references. Every derivable stream is unique and all sufficiently
large limits produce it. The grammar shares the entry normalization
function `describe` with the checker.

`MD5.pad_blocks` and `MD5.digest_length` give padding and output sizes.
`MD5.signature_bytes` proves that encoding the result in either byte
order recovers digest octets 8 through 15. This makes the v4 low-half
convention explicit and follows the v5 last-eight-octets rule.
`Context.verifyUnit_sound` and `Context.verifyUnit_complete` characterize
primary verification with sufficient fuel. `Context.verifyLink_declaration`
connects the actual declaration attribute to a unique primary, compatible
declaration, matching names and the exact digest suffix.

These results concern the Lean digest model and accepted description
grammar. The compressor has independent test vectors but no separate
equivalence proof to an external MD5 implementation. A matching
64-bit digest cannot prove collision freedom, authenticity, complete
type equivalence, or agreement with IR. The checks do not establish
all tag and attribute requirements or byte-level correctness of Info.

Specification inheritance, friend entries, expressions, dynamic layout,
vendor attributes on expanded types, other type families and recovery
of producer identities lost when DIEs are copied across units remain
unsupported. A producer may hash a different representation before
emitting a unit. This checker never silently retries a different stream.
Split/package discovery, C++ ODR hashes and Clang producer identification
are outside the tested profile.

## Reproduce

```sh
lake build --wfail +Silmaril.Dwarf.Types.Signatures.Tests
lake env leanchecker --fresh Silmaril.Dwarf.Types.Signatures.Tests
python3 docs/ssa/dwarf/type-signatures.py
```

[Kernel tests](../../../Silmaril/Dwarf/Types/Signatures/Tests.lean)
check full RFC digests, two encoded units, explicit declarations, tag,
scope and name conflicts, and a modified byte size.
The [Python driver](type-signatures.py) constructs streams from the
fixtures' independent C layouts, computes full digests with hashlib
and runs the [Lean client](../../../examples/dwarf/TypeSignatures.lean)
on freshly linked GCC images. It needs x86-64 LP64 Linux and GNU
objcopy. Images and oracle files stay in a temporary directory.

With GCC 14.2, both primaries and the signature-only proxy verified in
all four combinations of DWARF 4/5 and DWARF32/64. The client rejected
an ambiguous destination and a proxy without the opt-in. For the
[bit-field fixture](types.c), the v4 signature also verified. In v5
GCC advertised `0x19803581cc706365`, which the independent driver
reproduces by omitting both data bit offsets. Including them gives
`0x1d4948aff3b3ad85`. The checker rejects the differing header.
This observation describes the fixture and compiler version only.
