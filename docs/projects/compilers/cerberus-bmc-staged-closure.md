# Staged SMT closure for finite CAT relations

[`FiniteGuarded.Staged`](../../../Silmaril/Logic/Smt/FiniteGuarded/Staged/Thms.lean) emits positive transitive closure as a block of Boolean declarations and equality assertions. The current [`FiniteGuarded.warshallTerms`](../../../Silmaril/Logic/Smt/FiniteGuarded/Defs.lean) substitutes the previous expression at every use. The staged encoder instead builds directly from the same recurrence. It does not traverse or flatten an expanded tree.

For an input matrix `R` and a pivot list `ks`, stage zero asserts `s[0,a,b] = R[a,b]`. Each subsequent equation is

```text
s[j+1,a,b] = s[j,a,b] or (s[j,a,k] and s[j,k,b])
```

where `k = ks[j]`. The output is the last matrix of variables. There are exactly `(ks.length + 1) * n²` fresh declarations and as many equations for `n` vertices. Each input term occurs once on the right-hand side of a stage-zero equation; every later right-hand side uses only three preceding-stage variable occurrences. `warshall` uses the same reversed pivot order as the existing CAT encoder. Guard masking remains the caller's job, and no identity edges are added.

`compile` checks that names are distinct in the *combined* context, including any original declarations and all generated cells. A prefix is a naming convenience, not a freshness assumption. `projects` forces every stage to the corresponding Boolean prefix closure, and `projected_eval` equates the output's `Term.eval` with the existing expanded term under the original context. These theorems assume the original input terms evaluate to Booleans in that context: an undeclared input name does not become valid merely because a fresh cell with that name was declared. In the other direction, `extend_holds` constructs a model of the stages from a well-sorted original model with Boolean input cells, `extend_agrees` preserves the old declarations, and `eval_extend` preserves successful evaluations of old terms. The canonical extension is a reference model construction, not a fast CAT evaluator.

The three-vertex regression evaluates every stage equation and the output using `Term.eval`. It checks the active and inactive middle vertex, agreement with the expanded term, no invented diagonal edge, preservation of an original integer assertion, rejection of a tampered cell, and rejection of name collisions.

## Checked CAT fragments

[`CatSmt.Staged`](../../../Silmaril/Cerberus/Bmc/CatSmt/Staged/Thms.lean) threads a declaration context and a list of defining equations through resolved bindings and checks. Simple bindings materialize the existing prepared expression with its endpoint filters. `.plus` and `.star` stage the guarded input directly, and `.star` adds the active diagonal only to the output. `.acyclic` tests the diagonal of the staged positive closure. References use earlier outputs rather than repeating their defining equations. A local binding-resolver theorem preserves the existing reserved-name, duplicate, and body-resolution errors in their original priority order.

`push_holds_iff` relates the flattened equations to their prefix and local block, assuming the earlier equations are Boolean in their own context. This evaluability is independent of truth and is propagated by `push_defined`. `push_interprets` transports the primitive inputs, and `push_eval` transports the interpretation of prior outputs. `extend_binding` and `extend_check` construct a model extension preserving the prefix and give the original CAT matrix or Boolean verdict. Check terms are separate from the equations: a false check does not make its defining equations unsatisfiable. The test threads two bindings and two checks in source order, including references to earlier staged outputs. It evaluates all accumulated equations and check terms using `Term.eval` with and without the guarded cycle, comparing the ordered verdicts against the equality-checked finite CAT test cache.

## Whole ordinary programs

[`CatSmt.Staged.Ordinary`](../../../Silmaril/Cerberus/Bmc/CatSmt/Staged/Ordinary/Thms.lean) first runs `Program.checkWith` with Unit interpretations. This uses the original resolution order, including `.missingHb` between bindings and constraints, without building any term matrices. The compiler reports the same CAT errors as `Program.evalChecks` before consulting the name allocator. After preflight it visits the original bindings and then constraints in order; its total reference lookup agrees with the resolved-reference semantics for accepted programs. The checked trace keeps each block's predecessor context and keeps the ordered verdicts separate from defining equations.

`project` starts with the final sorted model of the defining equations. At each block, original input interpretations and the already recovered references make its equations Boolean in their local context. Successful evaluation is preserved into the final context, so truth there establishes local truth. The proof recovers the next named output and eventually every original check result in order, without assuming any intermediate model satisfies its definitions. `extend` constructs a final model from a sorted, interpreted original model, preserves every original declaration, and recovers those same results, including false checks. `script_holds_iff` and `script_extension` assert the verdict terms only at final assembly. The whole-program fixture runs `Term.eval` over the full staged script, distinguishes guard-disabled satisfaction from guard-enabled rejection, rejects a changed cell, and tests resolver errors against a colliding allocator. No diagnostic output or UB correspondence is claimed.

## Checked global reader

The [staged global-reader variant](cerberus-bmc-global-scalar-init.md#staged-ordinary-rc11-variant) uses this compiler for the pinned ordinary RC11 block, preserving the earlier witness and scalar constraints. Its complete `Script.Holds` regression evaluates all staged assertions and checks the literal and visible RF edge decoded from the same model. Existing `CatSmt`, `WitnessSmt`, and global/parameter emitters still produce their original scripts.
