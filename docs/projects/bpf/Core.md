# CO-RE relocation of an eBPF section

[Defs](../../../Silmaril/Machine/BPF/Core/Defs.lean) models the **userspace**
Linux v6.18 libbpf relocation pass as pure functions in
`Silmaril.Machine.BPF.Core`. It consumes the public [BTF graph and extension
records](../../../Silmaril/Machine/BPF/BTF/Graph.lean) and
[ISA.Extended.Raw](../../../Silmaril/Machine/BPF/ISA/Types.lean) slots.
The input and output observations are metadata, candidate IDs and instruction
fields. No kernel, verifier or execution environment is involved.

## Integration

`relocateSection src dst profile ext sectionName code` starts with an empty
cache. It selects all matching section groups from `ext.relos` by literal
NUL-free name bytes, in order. The result is `Except Error State`. On success,
`State.code` contains the patched slots and `State.cache` contains the surviving
target IDs indexed by local root ID. A hard error returns no partially patched
state. A poison marker is a successful edit.

For a shared cache, use `sectionRecords` and fold `relocate src dst profile`
over the selected records, passing the previous cache with the next section's
code. Keep the graph pair and profile fixed. `resolve` exposes the original
and target values, validation policy, poison flag and narrowed pool without
writing code. Its optional prior pool must come from the same root and graph
pair. `patchAt` checks and applies a decision at a section-relative byte offset.

## Queries and matching

| Linux kind IDs | Computation | No matching candidate |
| --- | --- | --- |
| 0, 1 | Field byte offset, byte size | Poison |
| 2 | Field exists | 0 |
| 3, 4, 5 | Field signedness, left and right shifts in a 64-bit word | Poison |
| 6 | Original local root ID | Bypasses search |
| 7, 8, 9 | Target root ID, type exists, type size | 0 |
| 10, 11 | Enumerator exists, enumerator value | 0 for existence, poison for value |
| 12 | Directional structural type match | 0 |

* Type queries require the literal string `0`. Enum queries use one local
  index, then search by essential enumerator name. ENUM uses the signed
  32-bit container promoted to u64. ENUM64 uses the full bit pattern.
* Roots must have compatible raw kinds and the same essential name. ENUM and
  ENUM64 share a class. The last triple underscore flanked by non-underscores
  starts a flavor suffix. Local ID queries also allow anonymous roots.
* A field path begins with a root subscript. Local traversal records array
  indices and literal member names, eliding anonymous aggregates. Target
  traversal searches anonymous embeddings depth first and recomputes member
  offsets and strides. A final named zero-length array allows flexible indexing.
  Terminal subscripts support offset, size and existence only.
* Field compatibility admits changed integer widths, pointer referents and
  composite kinds. Ordinary type compatibility follows pointers, arrays and
  function signatures. Strict matching additionally compares resolved names,
  integer width and signedness, array length, and each local member or enum name.
  Extra target members are allowed. Behind a pointer, matching aggregate names
  and kinds suffice, including corresponding forward declarations.
* A successful search retains every hit. A total miss leaves the previous pool
  intact. Even existence hits must agree on bit offset. Numeric values must
  also agree. Width metadata comes from the first hit, as in libbpf.
* Bitfields use the smallest covering aligned read starting at the declared
  storage width, up to eight bytes. Left shifts depend on byte order. Local
  bitfield offset, size and left shift skip the original-value check. Right
  shift, signedness and existence retain it. Both type ID queries skip it.

## Patching

ALU and ALU64 require immediate source and write the low 32 bits. Literal
LDIMM64 checks the pair's reserved fields and writes both halves. Original
immediates and offsets in single slots are sign-extended for the u64 comparison.
LDX, ST and STX require a new offset at most 32767. A width change checks the
old size bits and encodability of the new size. Resizing is allowed for two
pointers or two integers whose encodings each differ from `BTF_INT_SIGNED`
(the full encoding comparison in libbpf). Other size changes poison direct
memory accesses. They do not prevent an immediate offset edit.

Missing-value poison takes precedence over original-value validation. It writes
libbpf's call marker `0x0bad2310` to each affected slot, including both halves
of a wide literal. A missing second slot, misaligned site, continuation-slot
site or out-of-section site is an error.

## Assumptions and limits

* Supply well-formed, standalone BTF and decoded records. Use `BTF.parse` and
  `BTF.parseExt` at the wire boundary. The relocation API does not revalidate
  entire graphs, externally supplied caches or program legality. It assumes
  eight-byte local pointers and four- or eight-byte target pointers. The caller
  chooses a common byte order for bitfield calculations.
* Use one explicit target graph and a contiguous section beginning at slot 0.
  ELF parsing, split/module BTF discovery, linking, weak subprograms, autoload
  selection and the generated-loader path are outside the model.
* Use nonnegative decimal int32 indices and at most 64 raw path components.
  Anonymous steps must lead through embedded aggregates to named members.
  Assume unique promoted names within each aggregate. Arithmetic uses naturals
  with u32 size and bit-offset checks. Assume intermediate size products fit
  u32 and sizes used as strides fit signed int. Shift queries require a nonempty
  field fitting in 64 bits.
* Comparisons bound combined recursion depth at 32. Modifier and size traversal
  use BTF graph bounds. For comparison with libbpf, keep size resolution within
  32 nodes. Error constructors, precedence on multiply invalid inputs and
  depth accounting can differ from C. Unsupported kinds fail to match.
* The proofs concern the Lean functions. They do not establish equivalence to
  compiled libbpf, preservation of arbitrary program behavior, or reachability
  or elimination of poison.

## Evidence

[Thms](../../../Silmaril/Machine/BPF/Core/Thms.lean) proves candidate agreement,
bitfield read coverage, exact memory offsets and wide values, and preservation
of section length and all slots outside the two-slot regions of selected
records. `moved_load` starts from a local member at index 0 and byte 0.
The target changes root ID, inserts a member, moves the original field to
byte `n ≤ 32767` and widens it from u32 to u64. The theorem gives the exact
new instruction, unchanged registers and arbitrary suffix, and surviving ID.
For an aligned, non-overlapping example choose `n = 8`.

[Checks](../../../Silmaril/Machine/BPF/Core/Checks.lean) includes kernel-checked
enum relocation and poison examples, executable vectors for all 13 kinds, and
validated wire round trips through both byte orders.

```sh
lake build --wfail +Silmaril.Machine.BPF.Core.Thms +Silmaril.Machine.BPF.Core.Checks
```

## Pinned references

Linux v6.18, commit `7d0a66e4bb9081d75c82ec4957c50034cb0ea449`.

| Source | SHA-256 of file |
| --- | --- |
| [tools/lib/bpf/relo_core.c](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/lib/bpf/relo_core.c) | `3314b11b5b3010f55170a8fa88404366dbef2aa7642b179985c337c2fce8a5f2` |
| [tools/lib/bpf/relo_core.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/lib/bpf/relo_core.h) | `d82819c5ca7e1b4a5e09f8462d4a839db4322b84f35d1f9650bc9fa2898ecb94` |
| [tools/lib/bpf/libbpf.c](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/lib/bpf/libbpf.c) | `18dfaded980283120005bd73f8ea6706fa2500655a6c924a3377d61a2cfe4267` |
| [tools/lib/bpf/btf.c](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/lib/bpf/btf.c) | `f5ddae60b2759c552632f862dba8562acb5aee58d1e06c057ce3b98b5b0c83f4` |
| [tools/lib/bpf/btf.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/tools/lib/bpf/btf.h) | `9b4145c32a2ff4bee241b23876dff788fb7b42f073a8f7564037a1b81705c307` |
| [include/uapi/linux/bpf.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/bpf.h) | `49628b45af2056037022909e72d8a09487f0e1cf0c8d0e51c3e0de89ae62aa03` |
| [include/uapi/linux/btf.h](https://github.com/torvalds/linux/blob/7d0a66e4bb9081d75c82ec4957c50034cb0ea449/include/uapi/linux/btf.h) | `757cfa95d42fdd1b64c0b4996bb9c18fd86b936466d3772e1b89de86d2835f15` |

[RFC 9669 §§ 3–5](https://www.rfc-editor.org/rfc/rfc9669.html#section-3)
specifies instruction encoding and classes. The Linux sources specify CO-RE.
