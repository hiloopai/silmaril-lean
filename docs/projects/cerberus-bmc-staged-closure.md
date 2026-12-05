# Staged SMT closure for finite CAT relations

[`FiniteGuarded.Staged`](../../Silmaril/Logic/Smt/FiniteGuarded/Staged/Thms.lean) emits positive transitive closure as a block of Boolean declarations and equality assertions. The current [`FiniteGuarded.warshallTerms`](../../Silmaril/Logic/Smt/FiniteGuarded/Defs.lean) substitutes the previous expression at every use. The staged encoder instead builds directly from the same recurrence. It does not traverse or flatten an expanded tree.

For an input matrix `R` and a pivot list `ks`, stage zero asserts `s[0,a,b] = R[a,b]`. Each subsequent equation is

```text
s[j+1,a,b] = s[j,a,b] or (s[j,a,k] and s[j,k,b])
```

where `k = ks[j]`. The output is the last matrix of variables. There are exactly `(ks.length + 1) * n²` fresh declarations and as many equations for `n` vertices. Each input term occurs once on the right-hand side of a stage-zero equation; every later right-hand side uses only three preceding-stage variable occurrences. `warshall` uses the same reversed pivot order as the existing CAT encoder. Guard masking remains the caller's job, and no identity edges are added.

`compile` checks that names are distinct in the *combined* context, including any original declarations and all generated cells. A prefix is a naming convenience, not a freshness assumption. `projects` forces every stage to the corresponding Boolean prefix closure, and `projected_eval` equates the output's `Term.eval` with the existing expanded term under the original context. These theorems assume the original input terms evaluate to Booleans in that context: an undeclared input name does not become valid merely because a fresh cell with that name was declared. In the other direction, `extend_holds` constructs a model of the stages from a well-sorted original model with Boolean input cells, `extend_agrees` preserves the old declarations, and `eval_extend` preserves successful evaluations of old terms. The canonical extension is a reference model construction, not a fast CAT evaluator.

The three-vertex regression evaluates every stage equation and the output using `Term.eval`. It checks the active and inactive middle vertex, agreement with the expanded term, no invented diagonal edge, preservation of an original integer assertion, rejection of a tampered cell, and rejection of name collisions.

## Next integration seam

[`CatSmt.exprTerms`](../../Silmaril/Cerberus/Bmc/CatSmt/Defs.lean) and `CatSmt.checkTerm` currently return terms only. A staged variant will have to thread an accumulated declaration context and assertion block through CAT binding and check compilation, so successive closures are fresh against both witness names and earlier CAT cells. At `.plus`, materialize the already guarded input and use the final matrix. At `.star`, keep the active diagonal disjunct outside that matrix. For `.acyclic`, reuse one shared closure and test its diagonal. To prevent inlining at binding references too, pass the named matrix outputs between bindings instead of rebuilding their equations. The existing `CatSmt` evaluation theorem and `projected_eval` give the local correspondence needed at each closure call.

This patch does not change `CatSmt`, `WitnessSmt`, or any emitted profile. After the staged CAT block is wired and proved equivalent, the [checked global reader](cerberus-bmc-global-scalar-init.md#smt-script-for-the-checked-three-row-profile) is the small regression to re-run with `Script.Holds` over the complete staged assertions, checking the same decoded value and visible RF edge. That complete evaluation is not claimed here.
