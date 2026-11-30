# Trace relations for sequential Rust model fragments

[`Silmaril.Semantics.Rust.BorrowRelation`](../../Silmaril/Semantics/Rust/BorrowRelation/Thms.lean)
relates the merged single-location Lean slices for
[Stacked Borrows](../../Silmaril/Semantics/Rust/StackedBorrows/Defs.lean) and
[Tree Borrows](../../Silmaril/Semantics/Rust/TreeBorrows/Defs.lean), and records
the boundary at which the merged
[RustBelt `Cell` slice](../../Silmaril/Semantics/Rust/RustBelt/Defs.lean) can
attach. All theorems here are statements about the merged standalone Lean slices,
not mechanized equivalences of the full POPL 2020, PLDI 2025, or POPL 2018
operational semantics or Miri.

## Explicit newest-tag trace domain and alignment

[`BorrowRelation.Event`](../../Silmaril/Semantics/Rust/BorrowRelation/Defs.lean)
defines an explicit newest-tag trace domain with two constructors, `.retag` and
`.write (value : UInt8)`, and no tag operand. Every event acts on the newest
live tag (or the root before the first retag). Because the restriction is baked
into the syntax rather than imposed as a dynamic filter, `stackedActions` and
`treeActions` translate any `events : List Event` directly into each slice's
public `Action` list:

- **Input and initial state.** Both runs start from one allocated, initialized
  byte `initial : UInt8`. `StackedBorrows.State.initial (Int.ofNat initial.toNat)`
  embeds the byte as an unsigned `Int` (`0..255`) with root stack `[0]` and
  `nextTag = 1`. `TreeBorrows.State.initial initial` stores the `UInt8` directly
  with root path `Tag.root = []` in `.unique` and fresh counter `1`.
- **Action and tag alignment.** `stackedActions` threads the current numeric tag
  `0, 1, 2, …`: `.retag` emits `.retag tag` and advances to `tag + 1`; `.write v`
  emits `.write tag (Int.ofNat v.toNat)`. `treeActions` threads a single
  root-to-leaf path `[], [1], [1, 2], …`: `.retag` emits `.retag tag .mutable`
  and advances to `tag ++ [fresh]` (with `fresh + 1`); `.write v` emits
  `.write tag v`. Each fresh tree path therefore ends with the exact numeric tag
  issued by Stacked Borrows.
- **Internal state invariant (proof).** In
  [`Trace.lean`](../../Silmaril/Proofs/Semantics/Rust/BorrowRelation/Trace.lean),
  induction on `events` keeps the current tag at the top of the borrow stack
  (`current :: below`, `nextTag = current + 1`) and maintains `OnChain` on the
  borrow tree: every stored `(t, p)` entry is a prefix of the current path with
  `p ∈ {.reserved, .unique}`, and `permissions.length = current + 1`. At the top
  of the stack, neither a write nor a default mutable retag pops any live tag.
  In the tree, every existing node is an ancestor of the current path, so the
  implicit read on `.retag` is local to all nodes (preserving `.reserved` and
  `.unique`) and `.write` is local to all nodes (setting all of them to
  `.unique`). The proof uses a private `import all` of `TreeBorrows.Defs` to
  access `State.permissions` because `TreeBorrows.Thms` currently exposes
  single-edge transition lemmas rather than live-path step lemmas; both public
  theorem statements in `BorrowRelation.Thms` use only the public runner APIs.
- **Output and observation alignment.** On this domain both runners succeed
  (`.ok`), per-event observations match under `projectObservation`
  (`.written ↦ some .wrote`, `.retagged path ↦ path.getLast?.map .retagged`,
  `.read _ ↦ none`), and the final payloads agree under the unsigned byte
  embedding (`stackedFinal.value = Int.ofNat treeFinal.value.toNat`). Note that
  the two runners differ in fault return shape (`StackedBorrows.run` returns
  `List Observation × Except Fault State`, retaining prefix observations on
  fault, whereas `TreeBorrows.State.run` returns
  `Except Fault (State × List Observation)`, discarding them), which does not
  arise inside `nested_agreement` because neither runner faults there.

[Stacked Borrows §3.2 and §§6.1–6.3, Figs. 2–4][stacked-pdf] ·
[Tree Borrows §§2.1–2.3, Fig. 1, and §3.2][tree-pdf]

## Scope of `nested_agreement` vs. the separating trace

[`nested_agreement`](../../Silmaril/Semantics/Rust/BorrowRelation/Thms.lean) is
universally quantified over every `initial : UInt8` and every finite
`events : List Event`, covering arbitrary nesting depth and interleaving of
unprotected mutable retags and whole-byte writes through the newest tag.
Explicit reads, shared references, interior mutability, protectors, raw
pointers, multi-byte allocations, and allocation/deallocation are outside this
theorem.

[`sibling_retag_separates`](../../Silmaril/Semantics/Rust/BorrowRelation/Thms.lean)
steps outside `Event` into the broader issued-tag fragment where actions may
name any previously issued tag (verified by `StackedBorrows.AdmittedTrace`). It
shows that the newest-tag restriction in `nested_agreement` is load-bearing by
checking a concrete three-action trace from initial byte `10`:

1. Retag mutably from the root (`0` / `[]`), issuing child 1 (`1` / `[1]`).
2. Retag mutably from the root (`0` / `[]`) again, issuing child 2 (`2` / `[2]`).
3. Write `13` through child 1 (`1` / `[1]`).

Why these three actions separate the two models:

- **Stacked Borrows** reaches stack `[1, 0]` after step 1. Step 2 (`retag 0`)
  performs the `AccessWrite` stack effect for `0` before pushing `2`, popping
  every tag above `0`—including `1`—and leaving `[2, 0]`. Step 3 (`write 1 13`)
  then fails `FindGranting` with `Fault.noGrantingItem 1`, returning prefix
  observations `[.retagged 1, .retagged 2]`.
- **Tree Borrows** inserts `([1], .reserved)` on step 1 with a local implicit
  read via `[1]`. Step 2 inserts `([2], .reserved)` and runs an implicit read
  via `[2]`. Because `[1]` is not a prefix of `[2]`, that implicit read is
  **foreign** to `[1]`, and a foreign read on `.reserved` preserves `.reserved`.
  Child `[1]` therefore survives and, on step 3 (`write [1] 13`), activates
  `.reserved → .unique` (disabling foreign sibling `[2]`), succeeding with final
  byte `13` and observations `[.retagged [1], .retagged [2], .written]`.

[Stacked Borrows §§6.2–6.3, Figs. 3–4][stacked-pdf] ·
[Tree Borrows §2.2 (Example 7), Fig. 1, and §3.2][tree-pdf]

Extending the relation with explicit reads requires adding `AccessRead` (Fig. 3,
which disables `Unique` items above the granting item) to the Stacked Borrows
slice. Tree Borrows already models reads that preserve a foreign `.reserved` tag
or freeze a foreign `.unique` tag; for reads through older tags, a new trace
premise or state relation would need to account for those differing effects.
[Stacked Borrows §6.2, Fig. 3][stacked-pdf] ·
[Tree Borrows §2.2, Fig. 1][tree-pdf]

## Relationship to RustBelt `Cell`: ordinary-observation projection, not borrowing-policy equivalence

The merged [RustBelt `Cell` slice](../../Silmaril/Semantics/Rust/RustBelt/Defs.lean)
does **not** model dynamic borrow stacks or trees, retags, or mutable aliasing
policies. It models a fixed store of tagged `Slot.ordinary` and `Slot.cell`
32-bit words accessed through shared handles (`read`, `get`, `set`, `write`),
and [`RustBelt.Thms`](../../Silmaril/Semantics/Rust/RustBelt/Thms.lean) proves
that every admitted trace leaves every ordinary slot unchanged
(`step_preserves_ordinary`, `admittedTrace_preserves_ordinary`). Because the
slices formalize different abstractions, RustBelt `Cell` is **not** a candidate
for a borrowing-policy equivalence with Stacked Borrows or Tree Borrows.

Where RustBelt *can* attach is a narrower **ordinary-observation projection**:
comparing the values returned by a finite sequence of ordinary shared loads from
a single initialized ordinary slot holding an unsigned byte value (embedded as
`BitVec 32` by zero extension in RustBelt and as `Int` in Stacked Borrows),
given a map from each compared handle to that slot and a live shared tag over a
stable read-only region. Tree Borrows already includes `.shared` retags and
`.read` in its slice; starting from the root tag on the Stacked Borrows side
would first require adding ordinary shared retags (`SharedRO`) and `AccessRead`.
RustBelt's `admittedTrace_preserves_ordinary` would supply the stable ordinary
value on its side.
[RustBelt §§4.3, 5.3 (Fig. 5)][belt-pdf] ·
[Stacked Borrows §§3.5, 6.2–6.3][stacked-pdf] ·
[Tree Borrows §2.2, Fig. 1][tree-pdf]

Even that future projection theorem would relate only the merged Lean slices'
observable return values on a restricted read-only fragment—not establish a
formal correspondence to `λRust` operational semantics or RustBelt's Iris
logical relation and adequacy theorem. In the POPL 2018 paper, ordinary shared
loads are justified by lifetime-indexed fractured borrows, while `Cell` (§2.5.1,
§6.1 Fig. 6) is verified via non-atomic persistent borrows, `!Sync` thread
tokens, and temporary full access inside the library call bodies rather than
atomic whole-call steps. Connecting the merged `Cell` slice's call results to
paper executions would require a separate formal account of those call bodies
and premises. [RustBelt §§2.5.1, 4.3, 5.3, 6.1][belt-pdf]

## Reproduce

```sh
lake build --wfail +Silmaril.Semantics.Rust.BorrowRelation.Thms
scripts/check-layout.sh
lake env leanchecker Silmaril.Proofs.Semantics.Rust.BorrowRelation.Trace
lake env leanchecker Silmaril.Semantics.Rust.BorrowRelation.Thms
```

The rule references are to the published versions. The SHA-256 values identify
the author-hosted PDFs used for review.

| Paper | SHA-256 |
| --- | --- |
| [Jung et al., Stacked Borrows, POPL 2020][stacked-doi] ([PDF][stacked-pdf]) | `a342838a2c5c566e0374cad1f583837ed9c8abb68b62ec5ecc076c469c5d3439` |
| [Villani et al., Tree Borrows, PLDI 2025][tree-doi] ([PDF][tree-pdf]) | `2b804f5cd0a7855d603e5b8e19627d601f29307976cee1a765f52d9610077d80` |
| [Jung et al., RustBelt, POPL 2018][belt-doi] ([PDF][belt-pdf]) | `cadcc31e287cdb19b9faeffd807d85496c235b45259a16f9c1ac3a8acfad5cd9` |

[stacked-doi]: https://doi.org/10.1145/3371109
[stacked-pdf]: https://plv.mpi-sws.org/rustbelt/stacked-borrows/paper.pdf
[tree-doi]: https://doi.org/10.1145/3735592
[tree-pdf]: https://www.ralfj.de/research/papers/2025-pldi-tree-borrows.pdf
[belt-doi]: https://doi.org/10.1145/3158154
[belt-pdf]: https://plv.mpi-sws.org/rustbelt/popl18/paper.pdf
