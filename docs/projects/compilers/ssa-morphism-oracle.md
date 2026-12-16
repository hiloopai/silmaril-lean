# Point tests for Neel Krishnaswami’s nominal SSA machine

[Neel Krishnaswami](../../../NOTICES/KrishnaswamiSSA/README.md) wrote
*ssa-v2* and posed C4 in `notes/lab-assertions.md` §6.4. The proposed
rule (Ext) in `notes/lab-assertions-ideas.md` §6.8 requires both endpoint
typings. The pin is `80df7eaef18731316a51ccf036a32b6eb662b033`.
The theorems here are new Silmaril proofs. The pinned rules are unchanged.

**At derivably typed endpoints, (Ext) is sound and complete.** For all
valid equations at a contract, completeness by this last rule is equivalent
to typing completeness at that contract. The latter fails even on two
closed real allocation programs and the full semantic entailment oracle
of the standard heap. **Even arbitrary interleaving** of the proposed
region rule with the existing rules fails to prove this equation.

## Model and oracle

Fix a sequential `SSA.Ref.Model`, including its pure data, nominal
separation algebra and action interpretations. For soundness of the
original rules supply `Ref.Der.sound` with machine equivariance and
no invention of names, W1, W2, valid framed specifications and valid
table entries. The semantic point-test theorem itself needs none of
these extra laws.

The oracle in [Defs](../../../Silmaril/SSA/MorphismCompleteness/Defs.lean)
answers set inclusion. A region query has three parameters.

* The whole value environment.
* A **whole initial state** that splits as an owned state satisfying
  the precondition and an arbitrary frame.
* One forbidden **whole outcome**. This is either possible divergence
  or a nominal restriction of an exit with its payload and final
  state. The test does not depend on a choice of private names.

The formula holds if the initial state is admissible and the
safety-sensitive demonic weakest precondition of the complement of
the forbidden outcome holds there. Compare the two formulae by
entailment in both directions. Labels also bind their incoming entry
and argument. An assertion syntax implementing this oracle must denote
these formulae and admit the indicated parameters. This is an
expressiveness assumption outside the program data sorts. No encoding
of arbitrary heaps or nominal restrictions in a fixed standard data
context, decision procedure or computable proof search is assumed.

[Thms](../../../Silmaril/SSA/MorphismCompleteness/Thms.lean) connects the
tests directly to `lean/SSA/Run/Defs.lean` and `Ref/{Valid,Judge}.lean`.

| Declaration | Result |
| --- | --- |
| `outcome_ext`, `fault_full` | Point tests plus safety determine any optional outcome set. Fault and the full safe set fail the same tests. |
| `missing_divergence` | The empty set and divergence alone agree on every test forbidding an ordinary return. |
| `query_smul` | The point moves with the whole state and the environment under name permutations. |
| `eqReg_iff`, `eqLab_iff` | Semantic typings discharge safety. Equality of the two query sets then captures the exact agreement clause. |
| `extReg_iff`, `extLab_iff` | With sound original rules, the two derivations and validity are necessary and sufficient for a final (Ext). |
| `complete_iff` | For any fragment of regions, self-equations make typing completeness necessary. |

The [powerset development](../../../Silmaril/SSA/AssertionPowerset/Equations/Thms.lean)
has a different result type. Here the outer `none` is a fault and the
inner `none` is a possible infinite run. A blocked branch contributes
no outcome. These are exactly the observations of `Machine.out`.
The theorems concern `Ref.EqReg` and `Ref.EqLab`. They do not establish
contextual equality of threads.

## Why the typing premise matters

[HeapOracle](../../../Silmaril/SSA/MorphismCompleteness/HeapOracle.lean)
reuses the [sequential S8 calculation](ssa-sequential-exits.md).
For arbitrary real regions at the original heap specifications and
`HeapTypicality.effects`, `standard_iff` requires a possibly different
ghost sort on each side for S8’s specification-based `Admits`.
With an unrefined `LEqv`, `standard_of_LEqv` needs only one partial
typing, at any grade in any effect algebra. S8 then gives the original
equation as well.

In [the allocation example](../../../Silmaril/SSA/AllocationFreshness/README.md),
the exit forbids pointers to the new cell. It excludes arbitrarily
many dangling targets. `standard_gap` rules out both an original proof
and a final (Ext) with the given exits. `typing_bound` and
`no_final_ext` permit arbitrary **sound** equation tables while keeping
the standard allocation specification. No bound on table entries is
needed to exclude the typing. This argument alone does not exclude
every equational use of a larger table.

## Interleaving all the rules

[`WithExt`](../../../Silmaril/SSA/MorphismCompleteness/Extension.lean)
uses `BaseStructure.Step`, generated from `Der`. It permits arbitrary
nesting of the original steps and the region rule in §6.8. Both
endpoint typings can themselves use (Ext). The extension does not
add any new typing rule.

* [`of_der`, `of_typed`, `sound`](../../../Silmaril/SSA/MorphismCompleteness/Interleaved.lean)
  embed original proofs, prove completeness on typed endpoints and
  validate the extended calculus under the original model hypotheses.
* `interleaved_bound` compiles proofs into a table of valid equations
  satisfying the allocation invariant after every substitution. This
  table is a proof device. It absorbs (Ext) because
  `typing_bound_subst` works even for substitutions that lose support,
  by equivariance and the direction of the freshness entailment.
  The induction needs no substitution operation on grades.
* `not_C4` excludes the concrete equation in this extended calculus
  for **every** sequential effect algebra of the standard model.
  More generally the invariant works for every sound original table
  with `AllocationFreshness.BoundedEntries` and the same allocation
  specification. There is no claim for new primitive typing rules,
  extra program ghost sorts, the separate label analogue interleaved
  as a primitive rule, or tables without the bound.

## Reproduce

Run `lake build --wfail +Silmaril.SSA.MorphismCompleteness.Interleaved`.
Save the following as `Client.lean` and run
`lake env lean -DautoImplicit=false -DwarningAsError=true Client.lean`.

```lean
module
import Silmaril.SSA.MorphismCompleteness.Interleaved

open SSA SSA.Ref SSA.Std Silmaril.SSA.MorphismCompleteness

example : excludes (some (∅ : Set (Option Unit))) none ∧
    ¬ excludes (some ({none} : Set (Option Unit))) none := by
  simp [excludes_some]

example {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (model ℕ) Γ l}
    {P : Assn (model ℕ) Γ} {r s : RTm (model ℕ) Γ l .reg}
    (a : TypReg L r P) (b : TypReg L s P) (h : query P r = query P s) :
    EqReg L r s P :=
  eqReg_iff.mpr ⟨a, b, h⟩

#check not_C4 (SSA.HeapTypicality.effects ℕ)
#print axioms complete_iff
#print axioms standard_iff
#print axioms not_C4
```
