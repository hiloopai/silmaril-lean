# Ordered products and coproducts in Neel Krishnaswami’s calculi

**Neel Krishnaswami** wrote the binary calculi, their rules, models and
soundness proofs in *ssa-v2*, revision
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and permission notice](../../../NOTICES/KrishnaswamiSSA/README.md).
The ordinary constructors and binder conventions below are adapted from his
syntax. The indexed extensions, translations and proofs are new Silmaril
work. They make no corrections to the source calculi.

The reference is Krishnaswami’s *λ_iter, EEC with iteration, and the label
calculus*, `notes/lambda-iter-and-eec.md`, §§1–3, and
`lean/SSA/{Iter,Lab,EEC}/{Syntax,Eqv,Sem,Sound}.lean`. See also Jad Ghalayini
and Neel Krishnaswami, [The Denotational Semantics of SSA](https://arxiv.org/abs/2411.09347v2),
for the two effects and the binary SSA presentation.

## Syntax and expansion

Import [Thms](../../../Silmaril/SSA/IndexedKrishnaswami/Thms.lean).
Names below are in `SSA.Indexed`. The [shared foundation](ssa-indexed-products.md)
supplies `Dialect`, `Form`, `Data` and the ordered fold. Dialects are
`.binary`, `.unaryBinary`, `.indexed` and `.mixed`. An indexed node
retains a family `A : Fin n → T`, even when its result type coincides with
that of a child. Duplicate field types do not identify tags. To use named
fields, choose an enumeration `Fin n ≃ Name` and precompose the family
and operands with it. For a named tag, use the inverse enumeration.

| Judgment | Raw syntax | Native target | Equation presentation |
| --- | --- | --- | --- |
| λ_iter with effect ε | `Expr` | `SSA.Tm` | `expressions d ε` |
| λ_lab labels and regions | `Control` | `SSA.LTm` | `controls d` |
| EEC† values | `Value` | `SSA.EEC.Val` | `values d` |
| EEC† computations | `Comp` | `SSA.EEC.Cmp` | `computations d` |

Type-check at expanded types. Arity zero uses 1 or 0 for data and ⊤ or ∅
for additive computations. Arity one has the child's type. Arity two
uses exactly the binary type. Larger arities associate to the right with
no padding. A switch at arity one binds its argument. A larger switch
weakens the remaining arms under each intermediate sum binder. The
`letpair` binder and the fixed feedback interfaces of `iter` and `fix`
retain their native arities. The indexed-only profile uses indexed nodes
for the introductions and switches. It does not remove these binders.

Label products erase to **sums** of accepted payloads (`erase_labels`).
The label calculus has no constructor for a coproduct of labels. Its
regions branch on data coproducts. EEC† also has computation coproducts.
`EEC.matchSum` rebinds the stoup in each arm. `EEC.toC_labels`,
`toC_returns`, `car_labels`, `car_returns`, `ofTy_product` and
`ofTy_sum` verify the type translations.

## What is equivalent

For each grammar `expand_quote` proves exact recovery of every native term
by structural recursion. `Expr.mixed_not_injective` exhibits the obstruction
to a raw inverse. `split` uses equality of expanded syntax as its kernel.
The reverse composite is the identity on these classes. Different effects,
different local links and binary terms that merely have equal denotations
remain distinguishable.

`Profile` retains raw instruction types. `Data.lower_subst` checks
substitution for base sorts. `signatureEquivalence d` compares profiles
with `SSA.Sig`. Arrows are the native purity- and type-preserving
`SigMap`s on their expansions. The inverse quotes every instruction type.
Raw profiles with the same expansion are isomorphic.

For any native [equation semantics](ssa-equations.md) `A`, use
`institution d P A` with the presentation `P` in the table. For example,
`expansionIso d (expressions d .imp) A` is a natural isomorphism with the
binary institution along the signature equivalence. `quotationIso` gives
the return map. `changeDialect` compares two presentations directly.
The shared `forward_reverse` and `reverse_forward` identify both composites
with transport along the signature unit and inverse counit. This includes
sentences, model objects and model morphisms. The model category over a
profile is the complete native category over its expansion. `sat_expansion`
compares the two operands in the reduct along their explicit local link.

## Computation and substitution

Each grammar has a structural `subst` and an `expand_subst` theorem.
Use `substitution` or `EEC.substitution` to give raw images. Substitution
preserves surrounding spellings and quotes the inserted values.

[Linear substitution](../../../Silmaril/SSA/IndexedKrishnaswami/StoupLaws.lean)
also has a structural action on raw terms. `Control.ssubst` and
`Comp.ssubst` weaken the replacement at data binders. A fresh stoup,
including the one in each `matchSum` arm, shadows the incoming stoup.
In each namespace, `expand_ssubst` proves agreement with the native
substitution. `ssubst_stoup`, `ssubst_assoc` and `subst_ssubst` state
the unit, composition and interchange laws after expansion.
`Control.interp_ssubst` gives label sequencing and `Comp.interp_ssubst`
gives composition in the EEC† model. See Krishnaswami's
`lean/SSA/{Lab,EEC}/{Syntax,SubstLemmas,SemSubst}.lean`.

[The indexed equations](../../../Silmaril/SSA/IndexedKrishnaswami/Laws.lean)
are derivations in the original theories, independent of the syntax
quotient. In particular `Iter.cases_inj` computes to a strict let for any
effectful payload. `cases_inj_pure`, `Lab.cases_inj`, `EEC.vcases_inj`
and `EEC.ccases_inj` substitute the selected value. `EEC.matchSum_inject`
substitutes the selected computation for the stoup. Applying the source
soundness theorems interprets these equations in every corresponding model
that validates the side conditions.

[Coproduct η](../../../Silmaril/SSA/IndexedKrishnaswami/Elimination.lean)
recovers a continuation from its restrictions to the individual tags.
`Iter.cases_eta` gives a strict let of the scrutinee, even for an empty
family. `Iter.cases_eta_pure`, `Lab.cases_eta`, `EEC.vcases_eta` and
`EEC.ccases_eta` substitute the value. `EEC.matchSum_eta` substitutes
the computation for the stoup. The EEC† derivations work with every
uniformity side condition. They use the source binary rules in
`lean/SSA/{Iter,Lab,EEC}/{Eqv,Derived}.lean`.

Strict tuples evaluate in increasing index order. The data projection
and reconstruction theorems (`get_tuple`, `tuple_get`) require purity.
For additive products the corresponding λ_lab and EEC† laws apply to all
alternatives. `Iter.reindex_comp` and `get_group` describe reordering and
ragged regrouping of pure fields. `reindexAfter` binds the whole strict
tuple before reordering its value.
[`Iter.interp_tuple` and `interp_reindexAfter`](../../../Silmaril/SSA/IndexedKrishnaswami/Order.lean)
prove the evaluation order in every native indexed Elgot Freyd model.
Even a noninjective field map acts by a pure computation after the
ordered binds. This uses `lean/SSA/Iter/{Sem,SemSubst}.lean`.

## Changing the shape of a result

Fix row widths `w : Fin m → Nat`, flat field types `A : Fin n → T` and
a bijection `e : (Σ i, Fin (w i)) ≃ Fin n`. The type at row `i`, column
`j` is `A (e ⟨i, j⟩)`. Use Mathlib's `finSigmaFinEquiv` for row-major
order. For enumerations `new` and `old` of the same names, use
`singletonRows (new.trans old.symm)`. By `Connective.rows_singleton`
this gives one slot per row, with no extra binary type constructor.
Empty rows are allowed. Repeated types retain distinct positions.

| Judgment | Nest and flatten operations | Equality of the round trips |
| --- | --- | --- |
| [λ_iter data](../../../Silmaril/SSA/IndexedKrishnaswami/Regrouping.lean) | `Iter.nestProd`, `flattenProd`, `nestSum`, `flattenSum` | `VEqv` on values, `Eqv` for each strict result conversion |
| [λ_lab labels](../../../Silmaril/SSA/IndexedKrishnaswami/AdditiveRegrouping.lean) | `Lab.nest`, `flatten` | `LEqv` |
| [EEC† products](../../../Silmaril/SSA/IndexedKrishnaswami/AdditiveRegrouping.lean) | `EEC.nestProd`, `flattenProd`, `nestRecord`, `flattenRecord` | `VEq U` or `CEq U` |
| [EEC† coproducts](../../../Silmaril/SSA/IndexedKrishnaswami/RowSums.lean) | `EEC.nestSum`, `flattenSum`, `nestChoice`, `flattenChoice` | `VEq U` or `CEq U` |

For example, `Iter.flattenSum_inj` sends nested tags `i, j` to
`e ⟨i, j⟩`. `Iter.flatten_nestSum` and `nest_flattenSum` prove the
two composites on **arbitrary** sum terms by coproduct η. The
`_strict` rules bind the entire input before applying either pure map.
Apply `Rgn.Eqv.let_congr_tm` to use such an equation inside a lexical
region. EEC† also supports arbitrary stoups and arbitrary side conditions.

These are new derivations from Krishnaswami's binary β/η and congruence
rules. They use the same enumerations as the
[shared value-level results](ssa-indexed-products.md#values-and-computation).
They do not enlarge the institution's syntax quotient, commute two
effects, or automatically change a flat graph's dominance derivation.

## Check

```sh
lake --wfail build +Silmaril.SSA.IndexedKrishnaswami.Checks
lake env leanchecker --fresh Silmaril.SSA.IndexedKrishnaswami.Checks
make check CHECK_TARGETS=+Silmaril.SSA.IndexedKrishnaswami.Checks
```
