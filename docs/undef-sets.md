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
| `UndefSet.freeze` | `UndefSet α → Set α` | none; fixes every ordinary set, `∅` included |
| `UndefNSet.freeze` | `UndefNSet α → NSet' α` | none; a retraction of `.defined` |
| `UndefNSet.freeze'` | `UndefNSet α → Set α` | none; `= ↑freeze = UndefSet.freeze ∘ toUndefSet` |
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
lower one. Intersect on the ordinary branch with `NSet'.inter?` or a witnessed `interOf`/`interAt`.
A bottom-tagged variant with an actual lattice is separate work.

## Five different things

Keep these apart when modelling a language:

1. **Outer absence**: no result at all, e.g. `Option`'s `none` or `NSet'.inter?` returning `none`.
   It is a statement about the operation, not a value it produced.
2. **Ordinary arbitrary choice**: a set of possible values, e.g. `.defined univ`. Any value may be
   observed, and the program is still defined. An empty ordinary set (only in `UndefSet`, or on an
   empty carrier) means no value can be produced.
3. **Poison**: a value that is fine to compute with but makes later uses undefined. It is a
   propagation discipline over a value domain; these types provide the marker, not the
   propagation rules.
4. **Value-level `undef`**: the marker `.undef`, distinct from every set of ordinary values and
   above them in the order. `freeze` resolves it to the full ordinary choice.
5. **Execution undefined behaviour**: the whole execution has no meaning past this point. It lives
   in the semantics of runs (traces, outcomes), not in a value type, and is not modelled here.

LLVM's `undef`, `poison` and `freeze` inspired the names, but their exact semantics (per-use
choice of `undef`, poison propagation through instructions, immediate UB) are not encoded by these
types.
