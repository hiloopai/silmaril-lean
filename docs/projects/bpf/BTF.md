# Standalone Linux BTF and ELF extension metadata

[Defs](../../../Silmaril/Machine/BPF/BTF/Defs.lean) exports the executable API in
`Silmaril.Machine.BPF.BTF`. [Thms](../../../Silmaril/Machine/BPF/BTF/Thms.lean)
exports its laws. Only Lean's core library is required. The input is the contents
of each ELF section, already extracted. A typical caller uses

```lean
import Silmaril.Machine.BPF.BTF.Defs
open Silmaril.Machine.BPF.BTF

def readMetadata (btf ext : Bytes) : Option (Graph × Ext) := do
  let (order, g) ← parse { ptrBytes := 8, relocatable := true } btf
  return (g, ← parseExt order g ext)
```

## Wire contract

`decode` and `decodeExt` return the byte order and structured metadata.
`encode` and `encodeExt` require `wireFits`, which checks numeric ranges,
packed fields, counts, and nonempty extension groups. Use `parse` and
`parseExt` to require structural validation as well. Failure is `none`.
Inputs and outputs are lists of bytes. String offsets and type IDs are
preserved, including references to suffixes of NUL-terminated byte strings.

* Both orders use magic 0xeb9f, version 1, zero flags, 32-bit words and
  header-relative byte offsets. The profile requires exact lengths, contiguous
  subsections in declaration order, and no trailing bytes.
* `.BTF` has a 24-byte header. ID 0 is implicit void. IDs 1 and up index
  `Graph.types` in wire order. Kind 0 has no stored record. All 19 stored
  kinds have typed payloads. Unknown kinds, reserved bits and nonzero unused
  header fields fail decoding. FUNC linkage occupies vlen. ENUM and ENUM64
  retain the signedness flag and unsigned container bits. ENUM64 stores the
  low word first in either byte order. DECL_TAG uses a signed component
  index. Both tag kinds retain the arbitrary-attribute flag.
* `.BTF.ext` groups `FuncInfo`, `LineInfo` and `CoreRelo` by section name
  offset. Instruction offsets are **bytes within the ELF section**. The line
  and column are the high 22 and low 10 bits of `lineCol`. CO-RE kind codes
  0–12, type IDs and access string offsets are preserved. The decoder accepts
  24-byte legacy and 32-byte current headers and exact 8/16/16-byte records.
  An absent subsection may give its offset as zero. The encoder always emits
  the 32-byte header with cumulative offsets.

## Validation and downstream use

`Graph.valid p` checks the UAPI ID and name limits, initial and final NUL,
name presence by role, references, and kind-specific layout. `lookup` is
one-based and returns `none` for void. `resolve` strips qualifiers, typedefs
and type tags, returning `some 0` for void. `sizeOf ptrBytes` gives the byte
size of an object, including nested arrays. Incomplete types and void have no
object size. These queries work independently of validation.

* The caller chooses 4- or 8-byte pointers. The graph can use forward
  references and recursive pointers. The validator removes vertices with
  no remaining by-value dependencies, rejecting cycles through modifiers,
  array elements or composite members. Pointers end size recursion.
* Checks include integer encoding and width, float and enum sizes, regular
  integer array index types, object sizes, linkage, prototype targets,
  variadic sentinels and declaration tag targets/indexes.
* `memberSpan` computes a half-open **bit** interval. For legacy integer
  fields it adds the INT offset and uses its bit count. With kind_flag set,
  the packed offset has 24 offset bits and 8 width bits. Zero width denotes
  an ordinary member. Every member must fit. Struct spans must be ordered
  and disjoint. Union member offsets must be zero.
* DATASEC entries must refer to VARs with sufficient storage. A resolved
  section requires ordered, disjoint entries within its size. Only the
  relocatable profile permits size zero and defers these placement checks.
* Pass the **validated companion graph and its byte order** to `parseExt`.
  It checks order, section names, 8-byte instruction alignment, FUNC targets,
  line strings, and CO-RE root IDs and nonempty access strings. Consumers
  can use `Graph.stringAt r.accessStrOff` for the original access path.

## Guarantees and limits

The general roundtrips recover the graph or extension after serialization in
either order, for every representable value. They also hold with the checked
parsers for valid values. The reverse byte identity is tested on the compiler
fixtures. Legacy extension headers and absent offsets can normalize on
serialization. Theorems cover parser acceptance, non-dangling references,
NUL boundaries, terminal modifier resolution, member containment, absence of
by-value cycles and CO-RE reference/alignment checks.

This is a standalone metadata profile. Validation makes no equivalence claim
with Linux or libbpf acceptance. It does not check C identifier syntax, enum
value semantics, all modifier and tag placement rules, target ABI alignment,
instruction boundaries within code, line ordering, or CO-RE access grammar
and relocation semantics. Extern linkages are representable. Split/base BTF,
ELF relocation or loading, padded/reordered sections, extended records and
unknown header extensions are outside the profile. List traversal and repeated
dependency removal favor small proof examples. No performance or resource
bound is claimed for large graphs.

## Verification

```sh
lake build --wfail +Silmaril.Machine.BPF.BTF.Thms +Silmaril.Machine.BPF.BTF.Tests
lake env leanchecker Silmaril.Machine.BPF.BTF Silmaril.Proofs.Machine.BPF.BTF
```

[Tests](../../../Silmaril/Machine/BPF/BTF/Tests.lean) checks literal compiler
output against handwritten metadata in both directions, a separate graph
with expected words for all kinds, and malformed inputs. To regenerate the
compiler sections offline in an empty directory, use Debian Clang/LLVM
19.1.7 (3+b1) with this exact file name and source.

```sh
cat > sample.c <<'C'
struct S { unsigned n : 3; };
unsigned f(struct S *s) { return __builtin_preserve_access_index(s->n); }
C
for e in el eb; do
  clang-19 -target bpf$e -O2 -g -fdebug-compilation-dir=. -c sample.c -o $e.o
  llvm-objcopy-19 --dump-section .BTF=$e.btf --dump-section .BTF.ext=$e.ext $e.o
done
sha256sum el.btf el.ext eb.btf eb.ext
```

| Section bytes | SHA-256 |
|---|---|
| el.btf | `27b796006042fe827492c119359500a7b84b44634be8ddfdaf9ffecc775243d0` |
| el.ext | `193d8a1d9dca1e4655132f900e8b5bf938ba03f8d877cd496f84a65dcec94ade` |
| eb.btf | `03b5d28fb78c5d0860b740ffed321c09eb1d3cfeefc96aba331343ca2dc00c56` |
| eb.ext | `fdba8d3cffbc5a7ec4aba9054fd96c91b2093e5fc0357b165a234ac38a75ed04` |

## Public sources

Linux v6.18, commit `7d0a66e4bb9081d75c82ec4957c50034cb0ea449`.
[RFC 9669](https://www.rfc-editor.org/rfc/rfc9669.html#section-3) describes
the instruction encoding. The metadata formats are specified by Linux.

| Specification | SHA-256 |
|---|---|
| [BTF UAPI](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/btf.h) | `757cfa95d42fdd1b64c0b4996bb9c18fd86b936466d3772e1b89de86d2835f15` |
| [Function, line and relocation records](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h) | `49628b45af2056037022909e72d8a09487f0e1cf0c8d0e51c3e0de89ae62aa03` |
| [BTF format, §§2 and 4.2](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/Documentation/bpf/btf.rst) | `c9bd6e871d7c4d481f44228fab23be985300f67c13653aae1bc98be5174bc736` |
