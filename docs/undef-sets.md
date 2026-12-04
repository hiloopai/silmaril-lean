# Nonempty sets, admissible sets and `undef`

Modules: `Silmaril.Prelude.NSet.{Defs,Thms}`, `Silmaril.Prelude.UndefSet.{Defs,Thms,Examples}`
(proofs in `Silmaril.Proofs.Prelude.{NSet,UndefSet}`). Namespace `Silmaril`.

These types model "the set of values an execution may produce" and a value-level undefined
marker. They are a foundation for nondeterministic semantics; they are **not** an encoding of
exact LLVM semantics (see the last section).

## The carriers

| Type | Value | Empty set allowed? | Inhabited? |
|---|---|---|---|
| `NSet α` (`NonemptySet α`) | a `Set α` with an element | never | iff `α` is (`NSet.nonempty_iff`) |
| `NSet' α` (`AdmissibleSet α`) | a `Set α`, nonempty if `α` is | iff `α` is empty (`NSet'.coe_eq_empty_iff`) | always (`NSet'.univ`) |

Use `NSet` when the carrier is known to be inhabited and you want the witness without a
hypothesis; use `NSet'` when the carrier may be empty (for example a type of results of a
function that cannot return). Under `Nonempty α` the two are order-isomorphic
(`NSet'.orderIsoNSet`). On an empty `α`, `NSet' α` has exactly one element, which is both `∅` and
`univ` (`NSet'.instUniqueOfIsEmpty`).

Both are `SetLike` and ordered by inclusion. Mathlib has `Set.Nonempty` as a predicate and some
bundled nonempty families with extra structure (`NonemptyCompacts`), but no bundled type for
either notion, so these are new structures rather than aliases.

### Operations and their premises

Operations never silently change their result when an invariant would fail; they take the exact
premise instead.

| Operation | `NSet` premise | `NSet'` premise |
|---|---|---|
| `singleton`, `⊔` (union), `prod`, `sum` | none | none |
| `univ` | `Nonempty α` | none |
| `iUnion f` | `Nonempty ι` (exact: `NSet.iUnion_nonempty_iff`) | `Nonempty α → Nonempty ι` (exact: `NSet'.iUnion_admissible_iff`) |
| `iUnionSeeded s f` | none | none |
| `interOf s t h` | `(s ∩ t).Nonempty` | `Nonempty α → (s ∩ t).Nonempty` |
| `interAt s t a ..` | — | a common element `a` |
| `iInterOf f h`, `iInterAt f a h` | nonempty intersection / common element | same, admissibly |
| `image f s` | none | `Nonempty β → Nonempty α` (exact: `NSet'.image_admissible_iff`) |
| `preimage hf s` | `f` surjective | `f` surjective |
| `preimageOf f s h` | nonempty preimage | admissible preimage |

`NSet'.inter? s t : Option (NSet' α)` is the partial intersection: `some u` iff `u = s ∩ t`
(`inter?_eq_some_iff`), and then `u` is the greatest lower bound (`isGLB_of_inter?_eq_some`);
`none` iff `α` is nonempty and `s ∩ t = ∅` (`inter?_eq_none_iff`). It is **not** a meet: when
`α` has two distinct elements there is no global meet in the inclusion order of `NSet` or
`NSet'` (`NSet.no_inf`, `NSet'.no_inf`, `NSet'.no_semilatticeInf`). Two admissible sets have a
lower bound at all iff their intersection is admissible (`NSet'.exists_lowerBound_iff`).

## Value-level `undef`

| Type | Ordinary branch | Marker | Order |
|---|---|---|---|
| `Undef α` | `.defined (a : α)` | `.undef` | none |
| `UndefSet α` | `.defined (s : Set α)`, `∅` allowed | `.undef` | inclusion, `.undef` a fresh top |
| `UndefNSet α` | `.defined (s : NSet' α)` | `.undef` | inclusion, `.undef` a fresh top |

These are dedicated inductive types rather than `Option`, `WithTop (Set α)` or `Undef (Set α)`,
so that their order and later class instances do not leak onto `Option` or compete with another
order on the same type. The orders are isomorphic to Mathlib's `WithTop` (`orderIsoWithTop`) for
reuse. `Undef α` carries no order and puts no requirement on `α`.

The embeddings `Undef.toUndefNSet : Undef α → UndefNSet α` (singletons) and
`UndefNSet.toUndefSet : UndefNSet α → UndefSet α` (forget admissibility) are injective and send
`.defined` to `.defined` and `.undef` to `.undef`; the second is an order embedding.

The ordinary full choice `full = .defined univ` is never `.undef`, even on an empty carrier where
`.defined ∅ = full` (`UndefSet.defined_empty_eq_full`): "every value is possible" and "undefined"
are different, and stay different when there are no values.

### Freeze

| Function | Type | Premise |
|---|---|---|
| `UndefSet.freeze`, `UndefSet.freeze'` | `UndefSet α → Set α` | none; fixes every ordinary set, `∅` included (`freeze'` is the same function, for uniform spelling) |
| `UndefNSet.freeze` | `UndefNSet α → NSet' α` | none; a retraction of `.defined` |
| `UndefNSet.freeze'` | `UndefNSet α → Set α` | none; `= ↑freeze = UndefSet.freeze' ∘ toUndefSet` |
| `UndefNSet.freezeStrict` | `UndefNSet α → NSet α` | `Nonempty α` |

All send `.undef` to the full set and are monotone for the top order. They are not injective and
do not reflect the order (`undef` and `full` freeze alike). `freeze` commutes with `map f` (image)
for every value iff `f` is surjective (`UndefSet.freeze_map_iff`); `UndefNSet.map f hf` also
takes `Nonempty β → Nonempty α`, as `NSet'.image` does.

### No meets in `UndefNSet`

Adding a top does not add lower bounds: two disjoint ordinary nonempty sets have no lower bound
in `UndefNSet α` (`UndefNSet.not_exists_lowerBound`), so there is no `Inf`, `SemilatticeInf` or
`Lattice` for this order when `α` has two elements (`UndefNSet.no_inf`,
`UndefNSet.no_semilatticeInf`). A meet that "returns `undef`" would be an upper bound, not a
lower one.

`UndefNSet.inter? : UndefNSet α → UndefNSet α → Option (UndefNSet α)` is the partial meet:

* `undef` is neutral: `undef.inter? y = some y` and `x.inter? undef = some x`, so two markers give
  `some undef`;
* two ordinary sets meet by `NSet'.inter?`: `some (.defined (s ∩ t))` when the intersection is
  admissible, `none` otherwise.

A `some` result is the greatest lower bound (`UndefNSet.isGLB_of_inter?_eq_some`), and `none`
holds exactly when the pair has no lower bound (`UndefNSet.inter?_eq_none_iff`). A disjoint pair
is never turned into `undef` (`UndefNSet.inter?_eq_some_undef_iff`: only two markers give it). On an
empty carrier `inter?` is never `none`. The witnessed `interOf`/`interAt` remain available on the
ordinary branch.
A bottom-tagged variant with an actual lattice is separate work.

## Five different things

Keep these apart when modelling a language:

1. **Outer absence**: no result at all, e.g. `Option`'s `none` or `NSet'.inter?` returning `none`.
   It is a statement about the operation, not a value it produced.
2. **Ordinary arbitrary choice**: a set of possible values, e.g. `.defined univ`. Any value may be
   observed, and the program is still defined. An empty ordinary set (only in `UndefSet`, or on an
   empty carrier) means no value can be produced.
3. **Poison**: in LLVM-like semantics, a value that may be computed with but makes certain later
   uses undefined, with rules for how it propagates through operations. These wrappers provide
   **no** poison marker and no propagation: `.undef` is a value-level undef marker only. A poison
   model needs its own marker and its own propagation rules, on top of or beside these types.
4. **Value-level `undef`**: the marker `.undef`, distinct from every set of ordinary values and
   above them in the order. `freeze` resolves it to the full ordinary choice.
5. **Execution undefined behaviour**: a judgment, or a tag on an outcome, in a separate execution
   semantics (traces, outcomes, refinement), not a value. Whether such a semantics keeps
   guarantees about the observable prefix before the undefined step is a choice of that semantics;
   nothing here fixes it, and nothing here models execution UB.

## `Poison`, `Uninit` and the `UB` result tag

Modules: `Silmaril.Prelude.Marker.{Defs,Thms,Examples}` and
`Silmaril.Prelude.UB.{Defs,Thms,Examples}`. Namespace `Silmaril`.

| Type | Ordinary branch | Marker | Attached semantics |
|---|---|---|---|
| `Poison α` | `.defined a` | `.poison` | none: no definedness, order or propagation |
| `Uninit α` | `.defined a` | `.uninit` | none: no definedness, order or readability |
| `UB α` | `.ok a` | `.ub` | `IsUB x ↔ x = .ub` (decidable); the chosen marker is `.ub` |

`Poison` and `Uninit` are nominal types with the shape of `Undef`. They are linked to it only by
the named, interpretation-only `equivUndef`, and to `Option` by `equivOption`. A model that has
both keeps them apart (for example `Poison (Uninit α)`).

`UB α` tags an *execution result* (item 5 above), not a value. Recognition and choice are
separate classes, as `HasDefinedness`/`HasUndef` are:

* `RecognizesUB α` with `IsUB : α → Prop`. `NoUB a := ¬ IsUB a` is decidable when `IsUB a` is.
* `HasUB α` chooses `HasUB.ub : α` with `HasUB.ub_isUB`. Uniqueness is the separate `UniqueUB α`.

`UB.flatten : UB (UB α) → UB α` is the join. `UB.fold : UB α → α` (given `HasUB α`) sends `.ok a`
to `a` and an outer `.ub` to `HasUB.ub`. It is an algebra for the join (`UB.fold_ok`,
`UB.fold_flatten`) and equals `flatten` on `UB (UB β)`.

| Assertion | Source | Result | Recognised as UB when |
|---|---|---|---|
| `UB.assert P a` (`[Decidable (P a)]`) | `P : α → Prop` on `a : α` | `UB α` | the check fails: `IsUB (UB.assert P a) ↔ ¬ P a` |
| `UB.assert' P a` (classical) | same | `UB α` | the check fails: `UB.assert'_eq_ub_iff` |
| `assertOn P a` (`[HasUB α]`) `= UB.fold (UB.assert P a)` | same | `α` | the check fails **or** `a` was UB already: `NoUB (assertOn P a) ↔ P a ∧ NoUB a` |

### Recognising and choosing markers

Each marker has a recognition class and a separate choice class, shaped like
`RecognizesUB`/`HasUB`. The predicates are exported; the chosen values stay qualified, so that
they do not collide with the constructors.

| Recognition (predicate) | Choice (value, law) | Module | Instances |
|---|---|---|---|
| `RecognizesUB` (`IsUB`) | `HasUB` (`HasUB.ub`, `HasUB.ub_isUB`) | `Prelude.UB.Defs` | `UB α` |
| `RecognizesPoison` (`IsPoison`) | `HasPoison` (`HasPoison.poison`, `HasPoison.poison_isPoison`) | `Prelude.Marker.Defs` | `Poison α` |
| `RecognizesUninit` (`IsUninit`) | `HasUninit` (`HasUninit.uninit`, `HasUninit.uninit_isUninit`) | `Prelude.Marker.Defs` | `Uninit α` |
| `RecognizesUnreachable` (`IsUnreachable`) | `HasUnreachable` (`HasUnreachable.unreachable`, `HasUnreachable.unreachable_isUnreachable`) | `Prelude.Unreachable.Defs` | none |

On the nominal carriers the predicate is exactly the constructor (`Poison.isPoison_iff`,
`Uninit.isUninit_iff`), decidable with no `DecidableEq` on the payload. No uniqueness is
required, and the classes are independent of one another. A type may carry several, with
overlapping or disjoint recognised values, and none implies another
(`Prelude.Unreachable.Examples`). There are no instances on `Option`, bare `Set`, or an order's
`⊥`/`⊤`.

Nothing here adds an order, definedness, divergence or propagation notion. Sets of outcomes,
Hoare/WP rules and a bind API are left to other work.

LLVM's `undef`, `poison` and `freeze` inspired the names, but their exact semantics (per-use
choice of `undef`, poison propagation through instructions, immediate UB) are not encoded by these
types.
