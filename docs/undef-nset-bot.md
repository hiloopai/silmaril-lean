# Bottom-tagged choices and the generic `undef` integration

Modules:

- `Silmaril.Prelude.UndefNSetBot.{Defs,Thms,Examples}` (proofs in
  `Silmaril.Proofs.Prelude.UndefNSetBot`): the bottom-tagged carrier. It imports only
  `Silmaril.Prelude.NSet` and Mathlib's order library, not the generic definedness API.
- `Silmaril.Prelude.UndefFreeze.{Defs,Thms,Examples}`: `HasDefinedness`, `HasUndef` and `Freeze`
  instances for `Undef`, `UndefSet`, `UndefNSet`, `UndefNSetBot`, `NSet` and `NSet'`, with their
  laws.

Both build on [the top-tagged carriers](undef-sets.md) (`Silmaril.Prelude.UndefSet`) and on the
generic `Silmaril.Prelude.Definedness` and `Silmaril.Prelude.Freeze`. Namespace `Silmaril`. As
there, nothing here encodes exact LLVM semantics or operational undefined behaviour.

## `UndefNSetBot α`

```lean
inductive UndefNSetBot (α : Type u) where
  | defined (s : NSet' α)
  | undef
```

It has the same branches as `UndefNSet α` but a different order: inclusion on admissible sets, and
`.undef` a fresh **bottom**. It is its own inductive type, so neither this order nor Mathlib's
`WithBot` instances reach `UndefNSet`, `Option` or `WithBot`. The order is
`WithBot (NSet' α)` (`orderIsoWithBot`).

It is a `DistribLattice` with a `BoundedOrder` on every carrier; no `Nonempty α` is required.

| | Ordinary `s`, `t` | With `undef` |
|---|---|---|
| `⊔` | `.defined (s ∪ t)` | `undef` is the unit |
| `⊓` | `.defined (s ∩ t)` if `s ∩ t` is admissible, else `.undef` | `undef` is absorbing |
| `⊤` | `full = .defined univ` | |
| `⊥` | | `undef` |

On two ordinary sets, `⊓` **is** the foundation's partial intersection `NSet'.inter?`, with its
outer `none` completed to the bottom (`inf_defined`). It is `.undef` exactly when `α` is
inhabited and `s ∩ t = ∅` (`inf_defined_eq_undef_iff`), which is exactly when `inter?` is `none`.

### Inhabited carrier: the powerset

`toSet : UndefNSetBot α → Set α` reads `.undef` as `∅`. Under `Nonempty α` it is an order
isomorphism `orderIsoSet : UndefNSetBot α ≃o Set α` with inverse `ofSet`; only the marker goes to
`∅` (`toSet_eq_empty_iff`), and `toSet (x ⊔ y) = toSet x ∪ toSet y` (on every carrier),
`toSet (x ⊓ y) = toSet x ∩ toSet y`.

### Empty carrier: a two-point chain

When `α` is empty, the ordinary branch has one value, `.defined ∅ = full`
(`defined_empty_eq_full`), and the marker is a second, strictly below it
(`undef_lt_defined_empty`). The order is the chain `false < true` (`orderIsoBool`). It is not
isomorphic to the powerset: `Set α` has one point there (`not_nonempty_equiv_set`), and `toSet`
collapses both points (`toSet_not_injective`). This is why the marker is a fresh constructor and
not a reading of `∅`.

### Freeze is not monotone here

`UndefNSetBot.freeze` sends `.undef` to `NSet'.univ` and fixes ordinary sets, exactly like
`UndefNSet.freeze`. With the marker at the bottom it is monotone **iff** `α` is a subsingleton
(`freeze_monotone_iff`): if `a ≠ b`, then `undef ≤ {a}` but `univ ⊄ {a}`. On `Empty` and `Unit`
it is monotone, on `Bool` it is not. It is always monotone on the ordinary branch
(`freeze_monotoneOn`). Reading `.undef` as `∅` instead (`toSet`) is monotone, and below the freeze
(`toSet_subset_freeze'`).

## The top-tagged `UndefNSet` is unchanged

`UndefNSet α` keeps its order (`.undef` a fresh top) and its absence of meets
(`UndefNSet.no_inf`). Its partial meet is the foundation's `UndefNSet.inter?`, which returns
`Option`. There `.undef` is neutral, ordinary pairs meet by `NSet'.inter?`, and `none` is an
outer absence: the pair has no lower bound. A meet that "returned `undef`" would be an upper
bound, not a lower one. In `UndefNSetBot` the same `none` becomes the bottom, which is why the
bottom order is a lattice. On ordinary pairs the two agree: `inter?` gives `some (.defined u)`
iff `⊓` gives `.defined u`, and `none` iff `⊓` gives `.undef`
(`UndefNSet.defined_inter?_eq_some_iff_inf`, `UndefNSet.defined_inter?_eq_none_iff_inf`). On
the marker they differ: `inter?` treats it as neutral, `⊓` as absorbing
(`UndefNSet.undef_inter?_full_ne_inf`).

`UndefNSet.equivBot : UndefNSet α ≃ UndefNSetBot α` relabels one as the other. It preserves both
strata and commutes with freeze (`freeze_equivBot`), but is not monotone, and neither is its
inverse, on every carrier (`not_monotone_equivBot`, `not_monotone_equivBot_symm`).

## Generic definedness and freeze

| Carrier | `IsDefined` | `HasUndef` | `UniqueUndefined` | Marker vs. defined stratum |
|---|---|---|---|---|
| `Undef α` | `.defined _` | `.undef` | yes | no order |
| `UndefSet α` | `.defined _`, `∅` included | `.undef` | yes | `IsTop`, `AboveDefined`, not `BelowDefined` |
| `UndefNSet α` | `.defined _` | `.undef` | yes | `IsTop`, `AboveDefined`, not `BelowDefined` |
| `UndefNSetBot α` | `.defined _` | `.undef` | yes | `IsBot`, `BelowDefined`, not `AboveDefined` |
| `NSet α`, `NSet' α` | everything | none | (vacuous) | `AllDefined` |
| `Set α` | **no instance** | **no instance** | | |

The simp set is exact: `IsDefined (.defined s)`, `¬ IsDefined .undef`, `IsUndefined x ↔ x = .undef`,
and `(HasUndef.undef : T) = T.undef` (`hasUndef_eq`). Bare `Set α` gets no definedness, so
an empty plain set is never read as `undef`.

`Freeze` instances, each the foundation's operation (`freeze x = x.freeze` by `rfl`):

| Instance | Operation | `FixesDefined` via | `FreezesUndefTo` | `ResultDefined` | Monotone |
|---|---|---|---|---|---|
| `UndefSet α → Set α` | `UndefSet.freeze` | `.defined` | `univ` | n/a (`isDefined_defined_freeze`) | yes |
| `UndefNSet α → NSet' α` | `UndefNSet.freeze` | `.defined` | `univ` | yes | yes |
| `UndefNSet α → Set α` | `UndefNSet.freeze'` | `.defined` after `toUndefSet` | `univ` | n/a | yes |
| `UndefNSetBot α → NSet' α` | `UndefNSetBot.freeze` | `.defined` | `univ` | yes | on the defined stratum only |
| `UndefNSetBot α → Set α` | `UndefNSetBot.freeze'` | | `univ` | n/a | on the defined stratum only |

The instances `UndefSet α → Set α`, `UndefNSet α → NSet' α` and `UndefNSetBot α → NSet' α` are
each the only instance with their `FixesDefined` and `FreezesUndefTo` laws (`freeze_instance_unique`, from `Freeze.ext_of_laws`). The strict
conversions into `NSet α` stay named functions under `Nonempty α` (`UndefNSet.freezeStrict`,
`UndefNSetBot.freezeStrict`), with `freezeStrict_fixesDefined`. `Undef α` has no freeze
instance: it has no canonical choice for `undef`.

The bottom-tagged non-monotonicity is also an instance of the generic constraint
`Freeze.le_freeze_of_belowDefined` (`UndefNSetBot.freeze_not_monotone'`).

The embeddings `Undef.toUndefNSet`, `Undef.toUndefSet` and `UndefNSet.toUndefSet` preserve both
strata (`preservesDefinedness_*`), and `UndefSet.defined ∅` is defined
(`isDefined_defined_empty`) on every carrier, the empty one included.
