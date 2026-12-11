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
locals in binder order. The last local is nearest. With an additional
fixed input telescope, `consequencesAt` binds those inputs between
the candidates and locals. [Class-qualified relations](lem-qualified-relations.md)
use this form to keep the same dictionaries throughout the closure.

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

## A rule that first fires at ω + 1

The [example][seen] parses this complete `limit.lem` on both selections.

```lem
open import Pervasives
indreln [seen : bool -> nat -> bool]
  start : forall. true ==> seen false 0
and next : forall n. seen false n ==> seen false (n + 1)
and limit : forall. (forall n. seen false n) ==> seen true 0
```

Import `Silmaril.Logic.Lem.Indreln.Positive.Seen.Thms` for the
[operator and target equations][stages]. The selector `isa` is
`false` for HOL4 and `true` for Isabelle. The results hold for every
`δ : Core.TyEnv 0`. `Seen.group` gives a tree for each of the nine
written operands. The class reader selects the addition dictionary.
The numeral and quantifier trees use the standard literal and sugar
judgments. `agrees` supplies their operation laws in the linked
runtime. `steps` identifies every output on **any** candidate.
In particular the bound natural ranges over the whole carrier while
`seen` still denotes the candidate. No table for `seen` is an input.

| Stage | Rows present | Theorem |
| --- | --- | --- |
| Finite `k`, starting at zero | `false n` exactly for `n < k` | `finite_iff` |
| Union at ω | All `false n` | `omega_iff` |
| ω + 1 | All `false n` and `true 0` | `successor`, `least_iff` |

`source_least` proves leastness among the families closed under the
independent source meanings. `successor` identifies the **whole**
relation with that least model. `first_at_successor` exhibits the
fact missing from the union. `compiled_iff`, `hol4_iff` and
`isabelle_iff` give the same membership test for the nonrecursive
Core definition and the two induced target interpretations.

### File and model boundaries

Import [`Indreln.Positive.Seen.Link`][seen-link] for the typed
development. To keep kernel replay small, its imports contain
[six Num declarations][num] and a Pervasives re-export of Num.
The earlier model uses `Standard.fullPredicates`. The proofs derive
the numeral and addition equations from the actual primitive
publications and selected instances.

`Link.chain` replays the imports with the positive declaration rule
added to Standard. Kernel equality checks the preceding frame and
the world used to install the batch. The root uses an explicit
derivation with the checked file layout, header and original operands.
`Link.job_eq` identifies its scheduled installation. `Link.whole`
supplies its input law. The [regression][seen-tests] applies
`Source.Positive.site_admitted` to every admitted pinned model and
exhibits one such model. `Link.key` and `Link.exported_eq` identify
the public `Limit.seen` with the compiled predicate. These results
do not depend on automatic inference of the rule trees.

With the [pinned Lem compiler][check] and its full library, save the
example above as `limit.lem` and run `lem -hol limit.lem` and
`lem -isa limit.lem`. Both accept it and retain the universal
premise. HOL4 emits `Hol_reln` and Isabelle emits `inductive`.
The target proofs use Silmaril's interpretations. They do not
certify the generated scripts or invoke either native prover.

```sh
lake build --wfail +Silmaril.Logic.Lem.Indreln.Positive.Seen.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Indreln.Positive.Seen.Tests
```

[manual]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/language.md#L134-L160
[check]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1905-L1940
[defs]: ../../../Silmaril/Logic/Lem/Indreln/Positive/Defs.lean
[thms]: ../../../Silmaril/Logic/Lem/Indreln/Positive/Thms.lean
[tests]: ../../../Silmaril/Logic/Lem/Indreln/Positive/Tests.lean
[seen]: ../../../Silmaril/Logic/Lem/Indreln/Positive/Seen/Defs.lean
[stages]: ../../../Silmaril/Logic/Lem/Indreln/Positive/Seen/Thms.lean
[seen-link]: ../../../Silmaril/Logic/Lem/Indreln/Positive/Seen/Link.lean
[seen-tests]: ../../../Silmaril/Logic/Lem/Indreln/Positive/Seen/Tests.lean
[num]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L33-L300
