# Pure maps and uniformity in Neel Krishnaswami’s EEC†

**Neel Krishnaswami** wrote *SSA v2*, including the logical-predicate proof in
`notes/proofs.md` §8.12 and the uniformity question in
`notes/lambda-iter-and-eec.md` §7(1). The source revision is
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[attribution and third-party notice](../../../NOTICES/KrishnaswamiSSA/README.md).

The paper states the purity theorem for any model of §8.1. The pinned
Lean interpreter requires two iteration operators, including on terms
with no loops. This extension proves the paper statement on the original
typed syntax and leaves the [pinned interpreter](../Krishnaswami/EEC/Sem/Thms.lean)
unchanged.

## Using §8.12

Import [ModelPurity.Thms](Thms.lean). New names below are relative to
`Silmaril.SSA.ModelPurity`. The pinned names live under `SSA`.

1. Choose a cartesian distributive base `V`, a model `N : SSA.Model V`
   and a signature `S`. Make a `PureInterp S N` by interpreting the base
   types and pure instructions. There is no requirement to interpret any
   effectful instruction or supply either iteration operator.
2. Supply the original `Val` or `Cmp` and a proof of `t.isPure = true` to
   `I.val` or `I.cmp`. This test excludes both effectful instruction
   forms, linear application, iter and fix. It allows value abstraction
   and application to a value.
3. For returners use `I.toK_pure_ret t h`. For labels use
   `I.toK_pure_lab t h`. The former gives a base map from the context
   and the incoming payload to the outgoing payload. The latter reverses
   the payload direction. Neither result assumes that a witness is unique.

| Source in *SSA v2* | Lean result |
| --- | --- |
| §8.4, `lean/SSA/EEC/Sem.lean` | [Defs](Defs.lean) adapts the recursive interpretation, using the existing type interpretations and copowers. `ctx_eq`, `val_agrees` and `cmp_agrees` compare it to the full interpreter after `restrict`. The term equalities are heterogeneous because the context objects are defined by separate recursions. |
| §8.12 lemma 1, `lean/SSA/Cat/LogPred.lean` | Reuse [`Code.pred_reidx`, `pred_of_zero`, `pred_case` and the `Pres` lemmas](../Krishnaswami/Cat/LogPred/Thms.lean). |
| Lemmas 2–3 and (a)–(b), `lean/SSA/EEC/Purity.lean` | `PureInterp.fundamental` proves preservation in both directions together, including arbitrary intermediate computation types and the empty stoup. `good_ret` and `good_lab` identify the value-like elements. |
| §8.7 and the corollary of §8.12 | The [pinned soundness theorems](../Krishnaswami/EEC/Purity/Thms.lean) apply to all terms in an Elgot model. The new agreement results identify the pure subterms even when their types contain linear functions. |

## Which maps may witness uniformity?

Import [ModelPurity.Uniformity.Thms](Uniformity/Thms.lean). The following
results extend Krishnaswami’s proof and use his `CEq`, `VEq`, `Side`
and relational model.

* **Semantic purity.** `pres_iff_pure` proves the converse of
  `Model.toK_pure_of_pres` for any two good copowers. On either side,
  `semantic_ret` and `semantic_lab` characterize the image of the
  corresponding pure maps by preservation of the logical predicate.
  `validates_iff_included` gives the largest side condition for the
  source’s `Interp.Validates` test in a fixed model.
* **Purity up to equations.** `closure U` admits maps equal in the
  theory with condition `U` to a map it admits. `ceq_closure` and
  `veq_closure` prove equality of the resulting theories for every
  `U`. The proof replaces the map in the commuting square and the
  conclusion of each uniformity rule. `validates_equiv_pure` applies
  in every Elgot model. `appliedId_ret` and `appliedId_lab` witness
  strict enlargement of the syntactic test by a linear β-redex.
* **Why exclude arbitrary linear application?** The final example in
  §8.12 runs a thunk variable after unpacking a return. With a unit
  input and arbitrary output type `B`, `runThunk_toK` computes the
  projection onto that variable. `runThunk_pure_iff` says the return
  map at `B` must have a right inverse. In the relational interpretation
  a thunk can be empty. `runThunk_impure` and `runThunk_not_equiv_pure`
  give a counterexample even at unit output.
* **Uniformity in one model.** `rel_uniformity` transports finite
  reachability along any relational change of state satisfying the
  Kleisli square, without a totality or functionality premise. Thus
  the semantic-purity test can be stronger than uniformity in a given
  model. This result uses `lean/SSA/Model/Rel.lean`.
* **Consistency.** `not_inl_ceq_inr` extends the separation argument
  of `lean/SSA/Model/ConsistentEEC.lean` to any validated side condition
  and relational interpretation. `not_inl_ceq_pure_inr` gives the
  original signature restriction with both uniformity rules enabled.

These results do not identify all semantically pure terms with terms
provably equal to a pure one, prove full EEC† completeness, or identify
the two-effect test with every effect grading of the SSA paper.
The new interpreter is defined on pure terms only. Nothing here
constructs iteration on a model that lacks it.

## Checks

Using the repository’s pinned Lean and dependencies, build the
[examples](Checks.lean) and their imports from the project root.

```sh
lake build --wfail +Silmaril.SSA.ModelPurity.Checks
```
