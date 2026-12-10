# Declarative format relations

The shared substrate is a category over typed table carriers. An object is
`FormatObject := (T, R)` with `R : Silmaril.Formats.Bytes → T → Prop`. A
morphism from `(T, R)` to `(U, S)` is a function `f : T → U` together with
`∀ b t, R b t → S b (f t)`. The category and the table-only projection are in
[`FormatRelation.Defs`](../../../Silmaril/Semantics/Relational/FormatRelation/Defs.lean).

The identity fiber over a table type uses subtype morphisms whose underlying
function is `id`. [`Fiber.homEquiv`](../../../Silmaril/Semantics/Relational/FormatRelation/Thms.lean)
identifies that fiber with pointwise relation inclusion. The relation type has
the complete lattice inherited from functions into `Prop`. Its pointwise
supremum is disjunction, its infimum is conjunction, and arbitrary joins and
meets are existential and universal quantification over the index.
`FormatRelation.Subrelation valid` is the complete interval of relations below
a fixed valid relation.

`pullback f S b t := S b (f t)` and
`image f R b u := ∃ t, f t = u ∧ R b t` are exposed together with their
adjunction. `imageHom` is the canonical morphism into the image relation.

`DateFreeSumExample` is the recommended date-free carrier. It embeds each cell
into a richer sum carrier and proves `project_embed`, so it does not construct
an all-null date column. `DateFreeExample` remains as a separate nullable-date
semantics for callers that intentionally choose that representation. A
projected view uses the explicit image relation. No conversion function inserts
or coerces a date. An independent `noDates` policy can be met with the rich
relation before pullback. `mixed_profile_join` and
`mixed_profile_join_strict` demonstrate mixed-feature join inclusion and a
concrete strictness witness for witness-based allowlists.

Scoped verification from the repository root:

```sh
docker run --rm --network host \
  -v "$PWD:/workspaces/silmaril" -w /workspaces/silmaril \
  silmaril-lean-dev lake build --wfail \
  +Silmaril.Semantics.Relational.FormatRelation.Thms
```
