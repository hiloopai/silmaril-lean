# Ordinary shared reads across three Rust models

[`BorrowRelation.OrdinarySharedRead.agreement`][thms] compares the values
returned by the merged Lean slices for RustBelt, POPL 2020 Stacked Borrows, and
Tree Borrows on finite post-setup histories of ordinary shared reads of one
initialized byte. All theorems here are statements about these standalone Lean
slices, not mechanized equivalences of the full POPL 2018, POPL 2020, or
PLDI 2025 operational semantics or Miri.

## Canonical admitted fragment

The trace starts *after* setup at one initialized byte `byte : UInt8`, with
starting states coupled by [`Related`][defs] and a finite read history
parameterized by `handles : List RustBelt.Handle` satisfying
[`HandlesAt`][defs]:

- **RustBelt ([`RustBelt.Defs`][belt]):** `belt.ordinaryWord location = some (wordOfByte byte)`
  fixes an initialized `Slot.ordinary` at `location` in the pre-allocated store
  (other slots in `belt.slots` may hold `.cell` or other `.ordinary` words).
  `HandlesAt` requires every `handle ∈ handles` to resolve to `location`
  (`belt.handles[handle]? = some location`); `handles` may be empty, repeat a
  handle, or alternate among distinct aliasing handles. Each step runs
  `Operation.read`, which is a typed shared-store check rather than a dynamic
  borrow check (`Operation.get` is the `Cell` interface and returns
  `.error (.expectedCell handle)` on an ordinary slot).
  [RustBelt §§4.3, 5.3 (Fig. 5)][belt-pdf]
- **POPL 2020 Stacked Borrows ([`POPL20.Defs`][stack-defs] · [`POPL20.Thms`][stack-thms]):**
  the borrow stack is top-first. `TopShared stack tag` requires the head item
  to have tag `.tagged tag` and permission `.sharedRO` or `.sharedRW`; its
  protector, the stack tail `below`, and the fixed active call list
  `calls : POPL20.ActiveCalls` are arbitrary. Because the grantor is at index
  `0`, the prefix above it is empty, so no `Unique` items are disabled and no
  active-protector check can fail. `stack_access` proves `POPL20.AccessRel` at
  index `0` with unchanged stack, and `POPL20.access1_eq_some_iff` supplies the
  exact `access1` result.
  [Stacked Borrows §6.2, Fig. 3][stack-pdf]
- **Tree Borrows ([`TreeBorrows.Defs`][tree]):** `tree` is the unique state
  reached from `TreeBorrows.State.initial byte` by `.retag .root .shared`,
  which `tree_shared_exists` proves succeeds and issues `treeTag = [1]` for
  every byte (placing `[1]` in `.frozen` under `.root` in `.unique`). Every
  read executes `.read [1]`, which is local to both `[1]` and `.root` and
  leaves both permissions unchanged.
  [Tree Borrows §§2.1–2.3 (Fig. 1), §3.2][tree-pdf]

In this fragment, only RustBelt varies the handle index across aliases of
`location`; POPL20 Stacked Borrows and Tree Borrows read repeatedly through
their fixed top tag `.tagged tag` and canonical child `treeTag = [1]`.

## Observable payload in the POPL20 metadata simulation

`POPL20.access1` is a **borrow-metadata-only** check: it returns
`Option (Nat × Stack)` (the granting index and updated borrow stack) and does
not store scalar memory. In [`Defs.lean`][defs], `stackRead` and `stackReads`
act as read-only observation adapters around `access1`:

- `stackRead byte calls tag stack` runs `POPL20.access1 stack .read (.tagged tag) calls`
  and returns `some (next, byte)` **if and only if** the borrow check succeeds,
  otherwise returning `none` with no byte observation.
- `stackReads` threads the returned stack `next` across `handles.length` reads
  while keeping the externally supplied read-only `byte` and `calls` fixed.

Accordingly, the POPL20 side contributes the dynamic borrow-permission check
and stack-preservation guarantee, while the observed byte payload comes from
the external read-only byte held by the adapter rather than an internal
Stacked Borrows memory store.

`TopShared` accepts both `.sharedRO` and `.sharedRW` because both permissions
grant `.read` at index `0` in POPL20 Fig. 3 without mutating the stack. In
POPL20, an ordinary frozen `&T` retag pushes `.sharedRO`, whereas `.sharedRW`
is used for interior-mutable `&T` (`UnsafeCell`), two-phase `&mut`, and raw
pointers; admitting `.sharedRW` reflects POPL20's read-grant rule and does
**not** claim that RustBelt's `Slot.ordinary` models interior mutability.

## Value, observation, and error alignment

- **Payload domain:** `byte : UInt8` (`0..255`). Tree Borrows stores `UInt8`
  directly and `stackReads` observes `UInt8` directly. RustBelt stores 32-bit
  words (`Word := BitVec 32`, matching RustBelt §2.5.1's `i32` example), so
  `wordOfByte byte := BitVec.ofNat 32 byte.toNat` embeds the byte by unsigned
  zero-extension; `wordOfByte_toNat` proves `(wordOfByte byte).toNat = byte.toNat`.
  (By contrast, the older `StackedBorrows` slice in `BorrowRelation.nested_agreement`
  embeds `UInt8` into `Int` via `Int.ofNat`.)
- **Observation and fault shapes:** RustBelt returns
  `Except RustBelt.Fault (RustBelt.State × List RustBelt.Observation)` with
  `.value (wordOfByte byte)`; `stackReads` returns
  `Option (POPL20.Stack × List UInt8)` with `byte`; Tree Borrows returns
  `Except TreeBorrows.Fault (TreeBorrows.State × List TreeBorrows.Observation)`
  with `.read byte`. None of the three runners faults inside `agreement`.
- **Encapsulation boundary:** all public statements in [`Thms.lean`][thms] use
  only the public runner and adapter APIs. The private proof in
  [`Trace.lean`][trace] uses `import all` of `TreeBorrows.Defs` solely to
  unfold `State.initial` and `State.step` past Tree Borrows' `private` state
  constructor.

## Theorem scope and nonclaims vs. paper models

`agreement` is universally quantified over every `belt`, `location`, `stack`,
`tag`, `byte`, `tree` satisfying `Related`, every fixed `calls`, and every
finite `handles` satisfying `HandlesAt`. From those preconditions it derives
that all three runners succeed, preserve their starting states (`belt`,
`stack`, `tree`), and emit the same sequence `List.replicate handles.length byte`
under each model's observation wrapper.

Outside the theorem's scope (and not claimed):

- **Full paper semantics and Miri:** this is a value-observation relation on
  three standalone single-location Lean slices, not a formal correspondence to
  POPL 2018 RustBelt (`λRust` operational semantics, lifetime-indexed fractured
  borrows, or the Iris logical relation and adequacy theorem), full POPL 2020
  Stacked Borrows (multi-location machine or Coq soundness/optimization proofs),
  full PLDI 2025 Tree Borrows (`ReservedIM`, protectors, lazy initialization,
  multi-byte allocations), or Miri.
- **No borrowing-policy equivalence for RustBelt:** the RustBelt `Cell` slice
  has no dynamic borrow stacks, trees, tags, or retags; its check is a static
  slot-kind tag (`Slot.ordinary` vs. `Slot.cell`).
- **Post-setup only:** retagging during the history (e.g., POPL20 `retag1` /
  `reborrow1` or additional Tree Borrows `.retag` steps) is not included.
- **Excluded operations and features:** reads through older (non-top) POPL20
  tags (which disable `Unique` items above the grantor and check active
  protectors) or non-local Tree Borrows reads (which freeze foreign `.unique`
  tags), writes, `Cell` `get`/`set`, `UnsafeCell` / `ReservedIM`, raw pointers
  (`Untagged`), Tree Borrows protectors, call entry/exit transitions,
  allocation/deallocation, multi-byte layouts, lifetimes, and concurrency.

## What the positive and negative examples show

[`Tests.lean`][tests] contains four kernel-checked examples:

1. **Positive (three-model `agreement`):** instantiates `agreement` on boundary
   byte `255` (`0xFF`, exercising the top of the unsigned `UInt8` range) for
   three reads `[0, 2, 0]` through two aliasing RustBelt handles (`0` and `2`,
   alongside an unrelated `.cell 0` at handle `1`), an actively protected top
   `.sharedRO` item in POPL20 (`protector := some 4`, `calls := [4]`), and the
   canonical Tree Borrows child `treeTag = [1]`.
2. **Positive (POPL20-local `rfl`):** checks that `stackRead` also succeeds and
   preserves the stack for the `.sharedRW` branch of `TopShared`.
3. **Negative (POPL20-local guard, `rfl`):** a `.disabled` top item (outside
   `TopShared`) fails `access1`, so `stackRead` returns `none` and withholds
   the external byte observation.
4. **Negative (RustBelt-local interface, `rfl`):** invoking `Cell`'s `.get` on
   the readable ordinary slot at handle `0` (outside the `.read` fragment)
   returns `.error (.expectedCell 0)`.

Examples 3 and 4 are **single-model guard/interface rejections** showing that
the preconditions and operation choice are checked rather than vacuous. They
are **not** cross-model separating traces (contrast
`BorrowRelation.sibling_retag_separates` in the [two-model trace relation][pair],
which exhibits a single issued-tag trace that faults in Stacked Borrows and
succeeds in Tree Borrows).

## Reproduce

```sh
lake build --wfail +Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Tests
scripts/check-layout.sh
make check CHECK_TARGETS=+Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Tests
lake env leanchecker Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Defs
lake env leanchecker Silmaril.Proofs.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Trace
lake env leanchecker Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Thms
lake env leanchecker Silmaril.Semantics.Rust.BorrowRelation.OrdinarySharedRead.Tests
```

## References

Rule references are to the published versions; SHA-256 values identify the
author-hosted PDFs used for review (and the frozen POPL 2020 Coq artifact).

| Reference | Artifact / SHA-256 |
| --- | --- |
| [Jung et al., RustBelt, POPL 2018][belt-doi] ([PDF][belt-pdf]) | `cadcc31e287cdb19b9faeffd807d85496c235b45259a16f9c1ac3a8acfad5cd9` |
| [Jung et al., Stacked Borrows, POPL 2020][stack-doi] ([PDF][stack-pdf]) | `a342838a2c5c566e0374cad1f583837ed9c8abb68b62ec5ecc076c469c5d3439` |
| Stacked Borrows POPL 2020 [Appendix PDF][stack-appendix] · [Coq `bor_semantics.v`][stack-coq] | `30b01c304f1dd71099e070a6783217067e2c74363aaa9c1592c617261db5e0e2` · tag `popl20` (`1e98a4b8b70684247390b3cfee5c68b1a889ab30`) |
| [Villani et al., Tree Borrows, PLDI 2025][tree-doi] ([PDF][tree-pdf]) | `2b804f5cd0a7855d603e5b8e19627d601f29307976cee1a765f52d9610077d80` |

[defs]: ../../../Silmaril/Semantics/Rust/BorrowRelation/OrdinarySharedRead/Defs.lean
[thms]: ../../../Silmaril/Semantics/Rust/BorrowRelation/OrdinarySharedRead/Thms.lean
[trace]: ../../../Silmaril/Proofs/Semantics/Rust/BorrowRelation/OrdinarySharedRead/Trace.lean
[tests]: ../../../Silmaril/Semantics/Rust/BorrowRelation/OrdinarySharedRead/Tests.lean
[belt]: ../../../Silmaril/Semantics/Rust/RustBelt/Defs.lean
[stack-defs]: ../../../Silmaril/Semantics/Rust/StackedBorrows/POPL20/Defs.lean
[stack-thms]: ../../../Silmaril/Semantics/Rust/StackedBorrows/POPL20/Thms.lean
[tree]: ../../../Silmaril/Semantics/Rust/TreeBorrows/Defs.lean
[pair]: rust-model-relations.md
[belt-doi]: https://doi.org/10.1145/3158154
[belt-pdf]: https://plv.mpi-sws.org/rustbelt/popl18/paper.pdf
[stack-doi]: https://doi.org/10.1145/3371109
[stack-pdf]: https://plv.mpi-sws.org/rustbelt/stacked-borrows/paper.pdf
[stack-appendix]: https://plv.mpi-sws.org/rustbelt/stacked-borrows/appendix.pdf
[stack-coq]: https://gitlab.mpi-sws.org/FP/stacked-borrows/blob/1e98a4b8b70684247390b3cfee5c68b1a889ab30/theories/lang/bor_semantics.v
[tree-doi]: https://doi.org/10.1145/3735592
[tree-pdf]: https://www.ralfj.de/research/papers/2025-pldi-tree-borrows.pdf
