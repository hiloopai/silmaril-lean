# Types inside SQLite C functions and checked void-pointer inputs

**[Neel Krishnaswami](https://github.com/neel-krishnaswami)** authored
the typed λ_iter calculus and its metatheory in *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033`.
See the [source and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md).
These C2, pointer and comparison results are new Silmaril proofs.
They make no changes to the upstream calculus.

Import [`Silmaril.Compiler.C.CLifting.Views.Thms`](../../../Silmaril/Compiler/C/CLifting/Views/Thms.lean).
Names below are in `Silmaril.Compiler.C.CLifting.Views` unless qualified.
The [C lowering guide](sqlite-c-lifting.md) gives the exact source lines,
ELF addresses, input hashes, assumptions and commands. Coverage remains
**11 selected C and LLVM definitions**, with **three returning x86
comparisons and one open call boundary**. Checking more types adds no
binary coverage.

## Admission before projection

`Checked d a` is decidable for a proposed
[CallsABI dialect](sqlite-ssa-call-views.md) and a typed Ail program.
It checks the entry and allowed callees, dialect well-formedness and
all the local sorts returned by `bodyTypes?`. The scan includes block
bindings, initializers, explicit casts, both arms of a conditional and
expression annotations. A direct call checks the declared and decayed
prototype. Unit represents void. Integer sorts count bits, while the
separate C2 proof determines signedness and conversions. The conditional
also needs a predicate in the lowering. This checker is for the selected
single-block fragment. Unsupported syntax or depth beyond 12 rejects.

| C body | Important sorts beyond its prototype | Source proofs |
| --- | --- | --- |
| Eight constant queries | No additional sorts | `query_types`, `query_checked` |
| `sqlite3_str_length` | Local i1 predicate and `sqlite3_str` record | `length_types`, `length_checked` |
| `memjrnlFileSize` | `MemJournal*` local, `FilePoint` lvalue, i64 snapshot | `size_types`, `size_checked` |
| `pthreadMutexEnter` | Embedded `pthread_mutex_t`, function designator and discarded i32 reply | `enter_types`, `enter_checked` |

`Checked.void` proves admission of every projected local sort and
preservation of the ordered machine prototype, ABI and call table.
The projection replaces only data-pointer tags. Code pointers retain
their prototype. Named layouts remain authoritative in both views.
`enter_mlir_sorts` checks the embedded mutex operand in a scope that
includes the function designator and rejects the parent pointer in the
typed scope. `size_prototypes` shows why equal void prototypes cannot
justify a journal cast.

The type scan is a sort check. The C2 shape proofs still check each
executed operation. The separate [layout checks](../../../Silmaril/Compiler/C/CLifting/Views/Layout.lean)
compare record size, alignment and selected field offsets and storage
with the Cerberus calculations used by C2. `length_layout`, `size_layout`
and `enter_layout` cover the string, public file header, journal, nested
file point, mutex and anonymous pthread union. Unselected fields may
remain opaque. The file header mentions a forward-declared
`sqlite3_io_methods`. The recursive `FileChunk.pNext` layout is supplied
by the [shared profile](sqlite-ssa-simple-profiles.md). This C slice
only forward-declares `FileChunk` and never follows that link.

## Applying both pointer views

The shared profile constructs the typed and void-pointer λ_iter terms.
`Silmaril.SSA.SimpleProfiles.Nominal.viaVoid_eq` proves that both
lowerings produce the same term, including operation metadata.
Packet entry also checks an original descriptor and a live snapshot.

| Entry | Reconstruction obligations in address space zero |
| --- | --- |
| `SimpleProfiles.Nominal.lengthPacket` | A permitted null without provenance, or a readable 32-byte string object aligned to eight bytes |
| `sizePacket` | An eight-byte file header and a readable 80-byte journal at the same allocation and offset. A separately validated, writable eight-byte `sqlite_int64` output. All three are non-null and aligned to eight bytes |
| `enterPacket` | A 40-byte `sqlite3_mutex` and a readable, writable 40-byte `pthread_mutex_t` at the same live location. Both are non-null and aligned to eight bytes |

The header and the outer mutex only designate objects. The member or
journal descriptor carries the access requirements. These checks require
full object spans. The actual loads and stores still need their own
byte grants and C initialization evidence.

1. Use the original `PtrSpec` and `PtrContext` with `reconstruct?` to
   obtain a `Valid` pointer. `DataPtr.voidPtr` retains the original
   descriptor, address bits and allocation-relative location.
2. For an additional object view at offset zero, supply its descriptor
   to `pair?`. `pair_spec` characterizes success. `pair_location`
   supplies the equalities of bits and provenance needed below.
   The context must recognize **both** effective object types.
3. `length_views`, `size_views` and `enter_views` relate the typed
   profile to the checked void packet. `version_agrees`,
   `length_agrees`, `size_agrees` and `enter_agrees` compare these
   results with C. The memory comparisons include the final heap.
4. `version_mlir`, `length_mlir`, `size_mlir` and `enter_mlir` connect
   the [ordered MLIR interpreter](sqlite-mlir.md). `length_fetched`,
   `size_fetched` and `enter_fetched` bind register arguments to checked
   packets and compare C2, LLVM and fetched x86. The pure version
   comparison needs no pointer evidence.

The application supplies trustworthy, current allocation identities,
object types and permissions. Registers or pointer bits cannot
reconstruct this information. `length_ready`, `journal_ready` and
`output_ready` derive numerical LLVM bounds and alignment. Defined
inputs, effective types, compatible aliasing and TBAA, absence of
races, and the machine code and stack premises remain necessary.
The mutex case preserves possible finite traces and post-states under
the supplied handler. Closed C2 still rejects the unresolved external.

[Kernel-checked examples](../../../Silmaril/Compiler/C/CLifting/Views/Tests.lean)
cover a missing local despite an unchanged prototype, a forbidden i1,
a wrong field offset, forged descriptors, stale provenance, a wrong
address space, misalignment, rejected casts and a denied helper. The
synthetic snapshot also admits a self-copy while retaining the write
grant and checks null separately from a live object.
