# Declarative format relations

The shared substrate is a category over typed table carriers. An object is
`FormatObject := (T, R)` with `R : Silmaril.Formats.Bytes → T → Prop`. A
morphism from `(T, R)` to `(U, S)` is a function `f : T → U` together with
`∀ b t, R b t → S b (f t)`. The category and the table-only projection are in
[`FormatRelation.Defs`](../../Silmaril/Semantics/Relational/FormatRelation/Defs.lean).

The identity fiber over a table type uses subtype morphisms whose underlying
function is `id`. [`Fiber.homEquiv`](../../Silmaril/Semantics/Relational/FormatRelation/Thms.lean)
identifies that fiber with pointwise relation inclusion. The relation type has
the complete lattice inherited from functions into `Prop`. Its pointwise
supremum is disjunction, its infimum is conjunction, and arbitrary joins and
meets are existential and universal quantification over the index.

`pullback f S b t := S b (f t)` and
`image f R b u := ∃ t, f t = u ∧ R b t` are exposed together with their
adjunction. `imageHom` is the canonical morphism into the image relation.

`DateFreeExample` gives a concrete carrier with integer and text cells and a
richer carrier with an additional date slot. The embedding inserts `none` for
the date slot and is a category morphism by pullback. A projected view uses
the explicit image relation. No conversion function inserts or coerces a date.
An independent `noDates` policy can be met with the rich relation before
pullback.

The first Parquet clause uses the existing typed table observation carrier in
[`WholeFile.Defs`](../../Silmaril/Formats/Parquet/WholeFile/Defs.lean). It
admits a fixed flat two-leaf PLAIN profile with an INT32 leaf at physical
schema position 0 and a BYTE_ARRAY leaf at position 1. The derivation requires
the checked envelope, both physical leaf bindings, every footer row-group
index, and `GroupWire` page evidence for each group. `openFileOrdered` rejects
swapped schema positions. The table observation keeps field names, nullability,
physical kind, row order, and duplicate row values. The relation is not the
unrestricted Parquet validity relation. Its feature set is a conservative
profile requirement, including a no-page file.

Scoped verification from the repository root:

```sh
docker run --rm --network host \
  -v "$PWD:/workspaces/silmaril" -w /workspaces/silmaril \
  silmaril-lean-dev lake build --wfail \
  +Silmaril.Semantics.Relational.FormatRelation.Thms \
  +Silmaril.Formats.Parquet.WholeFile.Thms
```
