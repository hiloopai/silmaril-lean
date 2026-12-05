# Staged SMT closure for finite CAT relations

[`FiniteGuarded.Staged`](../../Silmaril/Logic/Smt/FiniteGuarded/Staged/Thms.lean) emits positive transitive closure as a block of Boolean declarations and equality assertions. The current [`FiniteGuarded.warshallTerms`](../../Silmaril/Logic/Smt/FiniteGuarded/Defs.lean) substitutes the previous expression at every use. The staged encoder instead builds directly from the same recurrence. It does not traverse or flatten an expanded tree.

For an input matrix `R` and a pivot list `ks`, stage zero asserts `s[0,a,b] = R[a,b]`. Each subsequent equation is

```text
s[j+1,a,b] = s[j,a,b] or (s[j,a,k] and s[j,k,b])
```

where `k = ks[j]`. The output is the last matrix of variables. There are exactly `(ks.length + 1) * n²` fresh declarations and as many equations for `n` vertices. Each input term occurs once on the right-hand side of a stage-zero equation; every later right-hand side uses only three preceding-stage variable occurrences. `warshall` uses the same reversed pivot order as the existing CAT encoder. Guard masking remains the caller's job, and no identity edges are added.

`compile` checks that names are distinct in the *combined* context, including any original declarations and all generated cells. A prefix is a naming convenience, not a freshness assumption. `projects` forces every stage to the corresponding Boolean prefix closure, and `projected_eval` equates the output's `Term.eval` with the existing expanded term under the original context. These theorems assume the original input terms evaluate to Booleans in that context: an undeclared input name does not become valid merely because a fresh cell with that name was declared. In the other direction, `extend_holds` constructs a model of the stages from a well-sorted original model with Boolean input cells, `extend_agrees` preserves the old declarations, and `eval_extend` preserves successful evaluations of old terms. The canonical extension is a reference model construction, not a fast CAT evaluator.

The three-vertex regression evaluates every stage equation and the output using `Term.eval`. It checks the active and inactive middle vertex, agreement with the expanded term, no invented diagonal edge, preservation of an original integer assertion, rejection of a tampered cell, and rejection of name collisions.

## Checked CAT fragments

[`CatSmt.Staged`](../../Silmaril/Cerberus/Bmc/CatSmt/Staged/Thms.lean) threads a declaration context and a list of defining equations through resolved bindings and checks. Simple bindings materialize the existing prepared expression with its endpoint filters. `.plus` and `.star` stage the guarded input directly, and `.star` adds the active diagonal only to the output. `.acyclic` tests the diagonal of the staged positive closure. References use earlier outputs rather than repeating their defining equations. A local binding-resolver theorem preserves the existing reserved-name, duplicate, and body-resolution errors in their original priority order.

`push_holds_iff` relates the flattened equations to their prefix and local block, assuming the earlier equations are Boolean in their own context. This evaluability is independent of truth and is propagated by `push_defined`. `push_interprets` transports the primitive inputs, and `push_eval` transports the interpretation of prior outputs. `extend_binding` and `extend_check` construct a model extension preserving the prefix and give the original CAT matrix or Boolean verdict. Check terms are separate from the equations: a false check does not make its defining equations unsatisfiable. The test threads two bindings and two checks in source order, including references to earlier staged outputs. It evaluates all accumulated equations and check terms using `Term.eval` with and without the guarded cycle, comparing the ordered verdicts against the equality-checked finite CAT test cache.

## Remaining ordinary-program and global seam

The fragment does **not** yet compile `Program`. The next fold needs to start with an empty binding map and pair the staged bindings with the Boolean bindings in `Program.bindWith`, preserving lookup order and checking `.missingHb` at the same point. Check traversal must preserve `Program.constraints` order and `Constraint.checkWith` errors. CAT resolver errors must stay distinct from allocation/name-freshness failures; a separate resolution pass before allocating names can preserve the full resolver error even if a name supplied for an earlier block would collide. The fold invariant should carry prefix Boolean evaluability, paired reference interpretations, and old-model agreement; then use the fragment theorems for each resolved body. Finally append the ordered check predicates to the accumulated defining equations and prove the full script correspondence in both directions.

The existing `CatSmt`, `WitnessSmt`, and global/parameter emitters still produce their original scripts. Once the staged ordinary-program fold is proved, the [checked global reader](cerberus-bmc-global-scalar-init.md#smt-script-for-the-checked-three-row-profile) is the small regression to re-run with `Script.Holds` on all staged assertions, checking the same decoded value and visible RF edge. That complete evaluation is not claimed here.
