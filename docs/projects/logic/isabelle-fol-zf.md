# Isabelle first-order object logics

The [Isabelle2026 overview](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026/doc/logics.pdf)
refers to [Isabelle’s Logics, FOL and ZF](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026/doc/logics-ZF.pdf)
for the natural deduction systems in chapter 2 and set theory in chapter 3.

## First-order judgments

Import [IFOL.Thms](../../../Silmaril/Logic/Isabelle/Logics/IFOL/Thms.lean)
or [FOL.Thms](../../../Silmaril/Logic/Isabelle/Logics/FOL/Thms.lean).
All names below are relative to `Silmaril.Logic.Isabelle.Logics`.

* [Syntax and rules](../../../Silmaril/Logic/Isabelle/Logics/FOL/Defs.lean)
  implement the single individual sort fragment. Operation and predicate symbols
  are numbered separately at each arity. Terms and lifted substitutions come
  from UFOL. The object connectives are primitive except for defined negation
  and equivalence. This matters for intuitionistic implication and disjunction.
* `FOL.Seq` stores a scope `k`, local hypotheses and a goal.
  `system.derives Γ j` uses **whole sequents** from Γ as external leaves.
  Hypotheses inside a sequent are available for discharge. In `allI` the
  hypotheses are shifted past a fresh variable at index 0. In `exE` the result
  is shifted too. The witness cannot escape. `spec`, `exI` and equality
  substitution instantiate a formula using capture-avoiding substitution.
* `IFOL.toFOL` preserves every judgment and rule label. FOL adds exactly
  the source rule that concludes P from a subproof of P under ¬P.
* [FOL.code](../../../Silmaril/Logic/Isabelle/Logics/FOL/Coding/Thms.lean)
  distinguishes scopes, ordered contexts, arities and syntactic constructors.
  This injective numbering is intended for proofs. Its integers can be very large.

The source's `term` class is specialized to one sort. `Trueprop` is represented
by asserting an object sequent. The rules cover object conclusions. Pure
meta-equality reflection, Isabelle's parser, polymorphic type inference and
external proof replay are outside this fragment.

## Ordinary first-order semantics

[The comparison](../../../Silmaril/Logic/Isabelle/Logics/FOL/Semantics/Thms.lean)
uses every nonempty UFOL structure over `FOL.signature`. `FOL.models` is a
bijection of structure records in the base universe. The direct interpretation
also accepts larger carriers. `holds_toUFOL` and `holds_ofUFOL` give both
satisfaction laws at every assignment. Consequently both round trips yield
semantically equivalent formulas. The laws concern classical truth.
`validIn_toUFOL` covers open natural deduction judgments, and `sat_iff`
specializes the comparison to UFOL institution sentences.

`locallySound` checks every rule against the universally closed local
implication. `sound` lifts the result to trees when their external leaves
hold. For example, `IFOL.all_ex_eq` proves ∀x ∃y. x = y by reflexivity,
existential introduction and universal introduction. `IFOL.not_ex_all_eq`
uses a two-element structure to refute ∃y ∀x. y = x even in classical FOL.

## Release sources and verification

| Isabelle2026 source | SHA-256 |
|---|---|
| [IFOL.thy](https://isabelle.in.tum.de/repos/isabelle/raw-file/Isabelle2026/src/FOL/IFOL.thy), lines 28–103 | `8a2738c1dacac2116e0a167a67358a67158225174205fca1ba4deffec623773f` |
| [FOL.thy](https://isabelle.in.tum.de/repos/isabelle/raw-file/Isabelle2026/src/FOL/FOL.thy), lines 18–27 | `0885d0a674807a8d77a8321ac4078f4428a6107bc76b57d8110a9a317871b633` |

```sh
lake build --wfail +Silmaril.Logic.Isabelle.Logics.IFOL.Thms
```
