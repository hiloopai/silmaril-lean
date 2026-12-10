# Packed node sequences

A concrete, flat representation of the annotated trees of
[`Silmaril.Formats.AnnotatedTree`](../../../Silmaril/Formats/AnnotatedTree/Defs.lean),
following the storage idea of Araq's *"S-expressions, the nimrod way"*
(<https://nim-lang.org/araq/sexpressions.html>): store a whole tree as one
linear sequence of cells in pre-order, and give every interior node a **span**
field — the number of cells its subtree occupies, this cell included. The span is
the offset from a node cell to its next sibling, so with array-backed storage a
reader skips a subtree by advancing the index (a single addition, O(1)). This
reuses the Araq storage idea; it does not claim to reproduce any concrete Lisp or
Nim dialect. The sequences here are Lean `List`s, so the offset split is
`List.drop`, which is linear in the offset — the span is the random-access index,
not an O(1) list operation.

Read as S-expressions, the token leaves are atoms and each node annotation is the
node tag (or a source span), so a packed sequence is a tagged S-expression
serialized pre-order with subtree lengths. The representation is generic in the
annotation type `Ann` and token type `Tok`, so the same `flatten`/`decode` pair
is the untagged AST view (`Ann = Unit`) and the tagged CST view (`Ann` a span)
through one relabelling map.

Import `Silmaril.Formats.AnnotatedTree.Packed.Thms` and open
`Silmaril.Formats.AnnotatedTree`.

## Definitions

[`Packed/Defs.lean`](../../../Silmaril/Formats/AnnotatedTree/Packed/Defs.lean):

| Definition | Role |
| --- | --- |
| `Cell Ann Tok` | one packed cell: a `token` leaf, or a `node annotation span` opening a subtree of `span` cells |
| `NaryTree.flatten` / `flattenForest` | the pre-order encoding of a tree / forest |
| `NaryTree.size` / `sizeForest` | the cell count, i.e. the root span |
| `decodeForest` / `decode` | the partial inverse, following spans; `decode` requires exactly one well-formed root |
| `BinaryTree.flatten` / `decodeBinary` | the binary view, through `toNary` / `toBinary?` |
| `Cell.mapAnn`, `NaryTree.mapAnn`, `eraseAnn` | the tagged/untagged (CST/AST) relabelling |
| `Cell.token?`, `Cell.annotation?`, `NaryTree.annotations` | the token and annotation (span) projections |

A node cell is accepted by the decoder only when its span is positive and its
subtree fits in the remaining cells (`span ≤ rest.length + 1`). An overshooting
span is **rejected**, not silently clamped.

## Coherence theorems

[`Packed/Thms.lean`](../../../Silmaril/Formats/AnnotatedTree/Packed/Thms.lean), proved
in [`Proofs`](../../../Silmaril/Proofs/Formats/AnnotatedTree/Packed/Basic.lean):

* `flatten_length_eq_size`: a node's span is its subtree's cell count.
* `flatten_take_size` / `flatten_drop_size`: the span is the offset to the next
  sibling, and advancing it splits off exactly one subtree (an O(1) index jump
  with array-backed storage; `List.drop` here is linear in the offset).
* `decode_flatten`, `flatten_injective`, `flattenForest_decodeForest`, and the
  two-sided `decode_eq_some_iff`: decoding is a two-sided inverse of encoding, and
  the well-formed sequences are exactly the `flatten` images.
* `flatten_filterMap_token?` / `flatten_filterMap_annotation?`: the flat form's
  token and annotation projections agree with `NaryTree.tokens` and the pre-order
  node annotations.
* `flatten_mapAnn` / `decode_map_mapCellAnn`: relabelling or erasing the
  annotation channel commutes with encoding and decoding (the CST/AST adapter).
* `decodeBinary_flatten`: a `BinaryTree` round-trips through its n-ary and flat
  views.

## Non-isomorphism

The flat↔tree relation is **not** a bijection with arbitrary cell lists:
`flatten` is injective but not surjective, and `decode` is partial. A sequence
with a span that overshoots, a leftover tail, or more than one root is rejected.
Because the decoder rejects (rather than clamps) an oversized span, `flatten` is a
bijection precisely onto the decodable single-root sequences
(`decode_eq_some_iff`), and `[Cell.node 7 9]` decodes to `none` while the
canonical `[Cell.node 7 1]` decodes to the childless node
([`Examples.lean`](../../../Silmaril/Formats/AnnotatedTree/Packed/Examples.lean)).

## Concrete S-expression adapters

[`Silmaril.Formats.SExp.Concrete`](../../../Silmaril/Formats/SExp/Concrete/Thms.lean)
connects the library's S-expression types to this lane and instantiates the
tagged form with repository **source spans**:

* `SExp.equivNaryUnit`: proper `SExp α ≃ NaryTree Unit α` (atoms are tokens,
  lists are `()`-nodes); `SExp2.equivBinaryUnit`: dotted `SExp2 α ≃
  BinaryTree Unit (Option α)` through `SExp2.equivTreeOption`.
* `SpannedSExp α := NaryTree Silmaril.Formats.Span α`: the n-ary shape with a
  source byte range at every node. `SExp.ofSpanned` erases the spans to a plain
  `SExp α` (CST → AST), coherent with annotation erasure (`SExp.toNary_ofSpanned`).
* Instantiating `flatten`/`decode` at `Ann = Silmaril.Formats.Span` keeps the
  **source span** (where the text sits) in the annotation channel and the
  **cell span** (subtree cell count) in `Cell.node`'s `Nat`; `SpannedSExp.decode_flatten`
  round-trips and `SpannedSExp.flatten_spans` projects the source spans. The
  fixture exhibits a node whose source span and cell span differ.

A byte-level witness into the merged generic syntax lane
(`Silmaril.Formats.SyntaxRel`) remains a later, separate increment; these
adapters are concrete and self-contained.

## Relation to existing representations

This is distinct from the [S-expression arenas](sexp-arenas.md), which are a
random-access heap of pointer cells with sharing, cycles and reference counts.
The packed form has no indices or sharing: it is a single pre-order byte-string-like
sequence, the serialized shape, and is acyclic by construction.

## Later integration (deferred)

This increment is intentionally self-contained: it imports only the annotated-tree
core, not the generic syntax-relation lane. The generic lane is pending in
`#6673` (`Silmaril.Formats.SyntaxRel.{Thms,Abstract,Yield,Spell,Render,Recognize}`,
built over `Silmaril.Formats.Tokenization.Family`/`lift` and
`Tokenization.Bytes = List UInt8`). Do **not** import `SyntaxRel` here or make
this slice depend on it to land.

Once `#6673` has merged, a *thin* relation witness connecting the packed form to
that lane should live in a new leaf module — e.g.
`Silmaril/Formats/AnnotatedTree/Packed/SyntaxRel/{Defs,Thms}` — importing both
`Packed.Thms` and `Formats.SyntaxRel.Thms`, and **not** imported by anything in
this directory. The natural witness reuses the token projection already proved
here: `flatten_filterMap_token?` gives the ordered `List Tok` of a packed
sequence, so for a token family `R : Tokenization.Family Tok` the byte relation is
`Tokenization.lift R` on that projection, and `SyntaxRel`'s `Yield`/`Recognize`
(and `Spell`/`Render`/`Abstract`) relate `flatten`/`decode` to it. No generic
AST/CST relation API is introduced here; that remains #6673's.

Build the definitions, theorem headers and examples on the pinned toolchain with:

```sh
lake build --wfail +Silmaril.Formats.AnnotatedTree.Packed.Examples
```
