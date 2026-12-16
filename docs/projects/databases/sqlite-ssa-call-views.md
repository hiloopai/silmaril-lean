# Typed and void-pointer SQLite bodies

This companion extends the [nominal call dialect](sqlite-ssa-calls.md)
and its [x86-64 observations](sqlite-ssa-calls-x86.md).
**Neel Krishnaswami** authored *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`, including the λ_iter
syntax. See the [source notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The projection, snapshot checker and proofs here are new Silmaril work.

## Choose the sorts before typing the body

Import [Views.Syntax](../../../Silmaril/SSA/SQLite/CallsABI/Nominal/Views/Syntax.lean).
The namespace is `Silmaril.SSA.SQLite.CallsABI.Nominal`. The earlier
`Ty`, `Body` and `Site` interfaces are unchanged.

- Supply `Dialect.body` with the permitted atoms, entry prototype and
  call table. Supply `layouts` for records and set `allowI1` for
  predicates. `Dialect.WF` checks the original body and layouts.
- `Dialect.Sort` includes only permitted `LocalTy.atom` sorts,
  `.record tag` values with a layout, and `.i1` when enabled. A
  pointer to a forward-declared record needs only its atom. A member
  can point back to its own record. Keep the original table for
  `Storage.sort`, member offsets and extents in both views.
- `Dialect.iterSig` takes pure operation profiles over those local
  sorts and uses the original checked sites for effectful calls.
  `Dialect.voidTerm` projects a whole typed body and its binders.
  An intermediate i1, float or record does not add an ABI parameter.
  The operation semantics and any claimed purity are client obligations.
- `Body.voidPtr` maps every object pointer to `.ptr "void"`.
  Function pointers retain their prototype names. There is no
  conversion between function and object pointers. Only the permitted
  sort set is deduplicated. Argument multiplicity and order survive.

In [Views.Thms](../../../Silmaril/SSA/SQLite/CallsABI/Nominal/Views/Thms.lean),
`void_wf`, `void_local` and `check_void` apply in the forward
direction. `void_decl`, `void_env`, `void_site` and `void_call`
preserve the machine prototype, ABI, site and finite-return handler.
[X64.sysv_views and X64.linux_views](../../../Silmaril/X86/ABI/SQLite/CallsABI/Views.lean)
prove identical native decoding, including rejection. Heterogeneous
equality accounts for packet types indexed by the two signatures.
The void view alone can admit a different nominal pointee. Do source
admission before projection. The term transformation gives typing
preservation. It does not interpret arbitrary client operations or loops.

## Recovering a typed pointer

`DataPtr.voidPtr` projects the visible sort but retains the bits, optional
allocation identity and offset, and the original `PtrSpec` as separate
metadata. A source analysis or trusted memory model must supply that
metadata. Ordinary machine registers have no storage for it.

[reconstruct?](../../../Silmaril/SSA/SQLite/CallsABI/Nominal/Views/Pointers.lean)
takes a dialect, memory snapshot, expected descriptor and erased packet.
It returns a typed pointer with validity evidence only after checking

1. Exact descriptor equality, including tag, address space, extent,
   alignment, nullability and required read/write access.
2. Agreement with any known layout. A forward pointee still needs
   evidence for the claimed span before a non-null use.
3. Either a permitted null without allocation provenance, or a matching
   live block and exact address. The non-null case requires no wrap,
   a fitting aligned span, effective object type and the required
   permissions in that address space.

`pointer_spec` characterizes the checks. `reconstruct_spec` and
`pointer_roundtrip` show that successful recovery retains the entire
original packet. `use_void` eliminates this checked conversion under
an arbitrary continuation without changing its result, trace or state.
An invalid conversion produces no finite return.

The client must justify `PtrContext`, freshness of the allocation
identity, correspondence of the address space to the target ABI,
validity at the time of use, any aliasing assumptions and absence of
poison or undefined behavior. Recovery grants no right to change type,
weaken an access requirement or reuse a snapshot after invalidation.

[Examples](../../../Silmaril/SSA/SQLite/CallsABI/Nominal/Views/Examples.lean)
check local-only i1, an opaque pointee, the lock call under recovery,
missing and stale provenance, a different tag or space, permission
loss, misalignment, overflow of the block extent and nullable versus
forbidden null. The snapshot is synthetic. The binary coverage remains
the single callback described in the x86 guide.

```sh
lake build --wfail +Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Examples \
  +Silmaril.X86.ABI.SQLite.CallsABI.Views
lake env leanchecker --fresh Silmaril.SSA.SQLite.CallsABI.Nominal.Views.Examples
SILMARIL_REPLAY_MODULE=Silmaril.X86.ABI.SQLite.CallsABI.Views \
  lake env lean tools/compiler-explorer/Replay.lean
```
