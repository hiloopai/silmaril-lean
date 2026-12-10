# Lem directives and typed expansion

## Typed expansion

[Definitions](../../../Silmaril/Logic/Lem/Directives/Inline/Defs.lean) ·
[Evaluation](../../../Silmaril/Logic/Lem/Directives/Inline/Thms.lean) ·
[Consequence](../../../Silmaril/Logic/Lem/Directives/Inline/Transfer.lean) ·
[Tests](../../../Silmaril/Logic/Lem/Directives/Inline/Tests.lean)

Lem's [`inline_exp` and `build_subst`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend_common.ml#L100-L193)
instantiate types, supply the available arguments, abstract the remaining
formals and apply any surplus arguments. The code in
`Silmaril.Logic.Lem.Directives.Inline` implements these operations for the
[total, linked Core](lem-core.md).

- `subst` takes one typed term per free variable. Under a lambda, index zero
  stays bound and every argument moves out by one index. `eval_subst`
  identifies evaluation with evaluation in the substituted environment.
- `instantiate` specializes every binder and composes type arguments at
  every global. `eval_instantiate` uses pointwise agreement of environments
  across the resulting carrier equalities. Numeric indices are already ground.
- `expand` traverses the input once. Each global becomes a locally closed
  template. Each application contracts one lambda if exposed, including
  ordinary beta redexes. A template is never recursively expanded in that
  pass. This is neither a normalizer nor a claim of syntactic identity with
  Lem's printer.

Use `expand (definitions defs) t` to eliminate one nonrecursive batch.
`eval_definitions` proves equality with evaluating `t` in `defs.extend M`
for **every** old interpretation, type assignment and environment. There is
no agreement premise. Apply this operation from newest batch to oldest.

For other replacements, supply `Templates F G n` and prove `Represents`
at the primitive instances. This compares the value of each closed replacement
with the source primitive on common type carriers for every type assignment.
`eval_expand` then handles arbitrary higher-order open expressions.
`hol_eval_iff` gives exact evaluation of the emitted sorted HOL syntax
in the induced model. Typing alone cannot discharge the agreement premise.
The tests refute it for a well-typed but incorrect interpretation of
polymorphic `const`.

## Consequence

`corridor defs` eliminates defined symbols from sentences and extends
models by evaluation. `target_entails_iff` takes any model-expansive
corridor from the old fragment, for example the
[Isabelle/HOL family](lem-isabelle.md). Target consequence from the images
of the eliminated premises is equivalent to source consequence **in the
definition extensions**. It says nothing about independent interpretations
of the eliminated symbols, foreign code, or termination of recursive programs.

## Check

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Directives.Inline.Tests'
```
