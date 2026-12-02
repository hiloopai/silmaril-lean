# Milawa Level 6 local factor rule

The typed guard and Level 1 derivation for `CLAUSE.FACTOR-BLDR` follow
ACL2 8.7 at `bc6f4f49e81a0711214a8d91f0d06e0e084d2204`. The guard
matches the method tag, empty premise list, term and assignment-key
arities, and exact conclusion. A typed assignment represents the
source cons spine and the NIL or non-NIL status of each cdr. Duplicate
keys are allowed and the first binding wins. The conclusion disjoins
the smart-negated bindings in source order before the factor equality.
[Recognizer](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/factor-bldr.lisp#L545) ·
[Transformation](https://github.com/acl2/acl2/blob/bc6f4f49e81a0711214a8d91f0d06e0e084d2204/books/projects/milawa/ACL2/clauses/if-lifting/factor.lisp#L41)

`factorCheck_iff` and `factorFormula_iff` describe the typed guard and
the assignment-to-formula computation. `factorCheck_derives` proves
that every accepted local step derives its exact claim in the same
`Level1.Derives` context. `factorCheck_witness` gives existence of a
checked Level 1 appeal. The proof uses normal primitive arities and
exact membership of the following source formulas.

| Context list | Entry |
| --- | --- |
| `axioms` | `X = X` |
| `axioms` | `X ≠ NIL ∨ IF(X,Y,Z) = Z` |
| `axioms` | `X = NIL ∨ IF(X,Y,Z) = Y` |
| `theorems` | `X ≠ Y ∨ Y = X` |
| `theorems` | `X ≠ Y ∨ Y ≠ Z ∨ X = Z` |

The proof combines Level 1 instantiation, functional equality and beta
reduction. Lambda factoring holds the body fixed and transforms the
actual arguments. Equality of the instantiated bodies uses congruence
under simultaneous substitution.

This slice exports reusable contextual disjunction and equality support
and the local typed rule. Raw input decoding and recursive dispatcher
integration are separate boundaries. Checks use the root Lean toolchain.

```sh
lake build --wfail +Silmaril.Logic.Milawa.ClauseRules.Factor.Tests
lake env lean -DautoImplicit=false -DwarningAsError=true Silmaril/Logic/Milawa/ClauseRules/Factor/Tests.lean
make check CHECK_TARGETS='+Silmaril.Logic.Milawa.ClauseRules.Factor.Tests'
```
