# Monotone Lem relations

The [Lem grammar][manual] uses expressions as premises and conclusion
arguments. The [typechecker][check] puts the whole recursive group and
the rule's local variables in scope. Acceptance there does not establish
monotonicity. This guide describes the least model at the typed operand
level. See the [relation guide](lem-indreln.md) for source installation,
witnesses and executable modes.

## From operands to a model

Import `Silmaril.Logic.Lem.Indreln.Positive.Thms`. In
`Silmaril.Logic.Lem.Indreln.Positive`, a [`Clause`][defs] consists
of a local telescope, an open Boolean premise and a saturated conclusion.
The premise and **all** head arguments have the same context.
`Binders.extend (characteristic X) ρ` supplies curried predicate values
for the candidate family `X` in member order, then pushes the rule
locals in binder order. The last local is nearest.

Fix a model `M` of the earlier symbols and a type assignment `δ`.
`consequences M δ rs X` collects precisely the heads of rules enabled
at some local assignment, using `X` throughout. Supply a proof that
this operator is monotone. [`monotone_of`][thms] suffices when each
premise is monotone and an enabled rule retains its head as `X` grows.
Checking premises alone would admit the unconditional rule producing
`P (P false)`. Growing the candidate from empty to full removes the
false row from this operator.

- `denotes M δ rs mono` uses the complete lattice of predicate
  families. `unfold`, `closed_denotes`, `induction` and
  `strong_induction` work without continuity.
- `mem_iff` characterizes membership by all families closed under
  the rules. Full quantification over an infinite domain can occur
  inside an open premise.
- `model M rs h` requires monotonicity at **every** type assignment.
  `model_rel` identifies each Boolean answer.
  `model_iff` characterizes the entire table uniquely by leastness
  among the closed families at every assignment.

Earlier operations retain their model meanings. A source justification
must identify these clauses with the emitted operands of the original
group and prove the operation laws for the admitted interpretations.
A typed Core term alone does not justify an arbitrary source spelling.

## Compatibility with finite premises

`ofRule` reuses the existing compiler for tests, calls, conjunction
and disjunction. `consequences_ofRule` proves equality on every
candidate in the compiler's model. `denotes_ofRule` identifies the
least models and `model_ofRule` identifies their predicate tables
with the generated Core definitions. The existing finite derivation
and search results apply on this fragment. The general least model
imposes no finite-stage bound and provides no search algorithm.

The [regressions][tests] recover both mutual parity predicates and
prove the moving-head operator above is nonmonotone.

```sh
lake build --wfail +Silmaril.Logic.Lem.Indreln.Positive.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Indreln.Positive.Tests
```

[manual]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/language.md#L134-L160
[check]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1905-L1940
[defs]: ../../../Silmaril/Logic/Lem/Indreln/Positive/Defs.lean
[thms]: ../../../Silmaril/Logic/Lem/Indreln/Positive/Thms.lean
[tests]: ../../../Silmaril/Logic/Lem/Indreln/Positive/Tests.lean
