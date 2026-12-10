# Linked Lem inductive relations

Import [`Silmaril.Logic.Lem.Indreln`](../../../Silmaril/Logic/Lem/Indreln.lean)
for positive, mutually recursive rules over [Lem Core](lem-core.md). For a
given interpretation of the earlier symbols, the following describe the same
facts.

- Finite derivations by ground rule instances.
- Membership in the least family closed under the rules.
- Truth of a call to a generated, nonrecursive Core declaration.
- Truth of the expanded query in the induced sorted HOL model.

## From a Lem declaration to a block

The [Lem manual §7.6](https://www.cl.cam.ac.uk/~pes20/lem/built-doc/lem-manual.html#inductive-relation-definitions)
describes labelled, universally quantified implications. At upstream revision
[`3802cb04b53d`](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd),
the [declaration grammar][declaration] accepts an optional target selector
and [two nonempty lists][parser], each separated internally by `and`.
The first gives bracketed names and schemes. The second
gives rules of the form `label : forall locals . premise ==> name args`.
Locals may be annotated or omitted. The [typechecker][types] checks a Boolean
premise and equates the conclusion's declared type with the curried argument
types ending in `bool`. The [backend][backend] emits rules for the selected
target, including [`Hol_reln`][hol-reln] and Isabelle [`inductive`][isabelle].

The input to this API is a [linked block](../../../Silmaril/Logic/Lem/Indreln/Defs.lean).
A linker must carry out the following steps.

1. Resolve the relevant declarations and assign each member an index in
   `Fin m`. All members share a telescope of rank-one type parameters. Each
   has its own list of argument types from `Core.Ty`, including named types.
2. Give each rule a typed telescope of locals. Construct the head as an
   `Atom` with exactly one argument of the declared type at each position.
   All arguments are Core terms over the earlier fragment `F`.
3. Express the premise using `test`, `call`, `both` and `either`. A Boolean
   test may use earlier globals or higher-order locals. Occurrences of the
   current block can only be saturated positive calls at the shared type
   parameters. This excludes negation of a recursive call and passing a
   recursive symbol as an argument to an arbitrary function.
4. Decide `WellFormed` and store the proof in `Block.wf`. The block must be
   nonempty, relation names and rule labels must each be distinct, and every
   member must head a rule. These are restrictions of this interface. The
   scoped constructors already enforce typing and positivity.

The [surface parser](lem-surface.md) accepts more expressions than this
fragment. Resolving names and annotations, checking source polarity, choosing
targets, and justifying any rewrite into these constructors remain linker
obligations. Witness types, checkers and input/output function generation are
outside this translation.

## Leastness and derivations

Fix a type interpretation `T : Core.TypeModel`, an earlier term model `M`, and a type assignment
`δ`. A fact pairs a relation index with an argument tuple. `Relations T σ δ`
is the pointwise lattice of sets of those tuples. The body of the recursion
takes a set of rules and one candidate family. It produces each head whose
premise holds for some assignment of the rule's locals.

[Theorems](../../../Silmaril/Logic/Lem/Indreln/Thms.lean) prove joint
monotonicity and Scott continuity in the rule set and candidate family.
Conjunction needs a common upper stage for its two witnesses in a nonempty
directed set. `continuous_solution` uses the
[parameterized fixed point](../../../Silmaril/Semantics/Domain/Parameterized/Thms.lean)
to obtain continuity in the rule set. `Block.denotes_eq_iSup` gives the union
of finite iterates from the empty family.

- `Block.isLeast`, `induction` and `strong_induction` apply to all members
  simultaneously. Strong induction gives both membership and the invariant
  at recursive premises.
- `Block.chainClosed` proves closure under increasing countable chains.
  `admissible_iff` says the set of rule-closed families is Scott admissible
  precisely when no premise is enabled at the empty family.
- [`Block.ground`](../../../Silmaril/Logic/Lem/Indreln/Ground/Defs.lean)
  evaluates the tests and records the recursive premises in order.
  [`immediate_iff` and `derives_iff`](../../../Silmaril/Logic/Lem/Indreln/Ground/Thms.lean)
  identify one unfolding and finite derivability in `Semantics.SOS`. The
  correspondence is proved by induction on premises.

## Core declarations and internal HOL

[`Compile.definitions`](../../../Silmaril/Logic/Lem/Indreln/Compile/Defs.lean)
produces ordinary `Core.Definitions`. At arguments `xs`, the body for member
`i` asks whether **every** family of curried Boolean predicates closed under
**all** clauses accepts `xs` at `i`. The body binds its arguments, the candidate
predicates and then the locals of each rule. The [binder operations](../../../Silmaril/Logic/Lem/Indreln/Binders/Defs.lean)
preserve input order while shifting Core's nearest-binder indices. Application
and predicate representation use [Core's curried functions](../../../Silmaril/Logic/Lem/Core/Curried/Thms.lean).

[`relations_characteristic`](../../../Silmaril/Logic/Lem/Indreln/Compile/Thms.lean)
shows that every indexed family has a curried representative. This uses
classical Boolean characteristic functions and full function spaces.
`Compile.value_eq` identifies the generated function with the characteristic
function of the least predicate. `Compile.extend` keeps the earlier symbols
and hides the auxiliary conditional and quantifier symbols. `Compile.invoke`
calls the generated global in a later Core term. `Compile.query` inlines its
body. Both have the same membership test.

[`ToHOL.declaration` and `query`](../../../Silmaril/Logic/Lem/Indreln/ToHOL/Thms.lean)
return checked HOL terms. [Quantifier expansion](../../../Silmaril/Logic/Lem/Indreln/ToHOL/Defs.lean)
tests equality of a predicate with the constant-true function. The family
interpretation, earlier globals and Boolean conditionals have the induced
Core meanings. The unused quantifier slot may have **any** interpretation.
`eval_declaration_iff` and `eval_query_iff` give exact evaluation.
`sound` transfers an internal kernel proof between expanded calls in a common
context. `holds_of_proves` transfers it to universally closed Core assertions
about the globals in the generated interpretation.

For a scheme-preserving map of earlier fragments, [`Compile.holds_map`](../../../Silmaril/Logic/Lem/Indreln/Transport/Thms.lean)
proves the satisfaction condition for **any** Core sentence over the extended
fragment. The map fixes the type interpretation and the block's new symbol
identities. Injectivity is unnecessary.

These are semantic results in full, pointed models. The generated predicates
need not be computable. Restricted predicate spaces require a separate
representation argument. The translation does not certify external backend
output, construct HOL kernel proofs of the introduction rules, or establish
an institution comorphism for the entire source language.

## Upstream examples

The [linked inputs](../../../Silmaril/Logic/Lem/Indreln/Examples/Defs.lean)
and [characterizations](../../../Silmaril/Logic/Lem/Indreln/Examples/Thms.lean)
cover all inputs, including failed queries.

| Fixture | Interpretation and result |
| --- | --- |
| [`indreln.lem`][even] | Two successors implement `n+2`. The commented mutual example is given explicit signatures and labels. The two HOL predicates recognize residues 0 and 1 modulo 2. |
| [`indreln2.lem`][arith] | The declared Peano type has a distinct nominal identity with carrier `Nat`. `Z` and `S` denote zero and successor. Multiplication calls the generated addition global. `hol_mul_iff` identifies the result with ordinary multiplication. |
| [`basic_defs.lem`][tc] | The polymorphic `tc` base tests `r x x`. Transitivity adds no off-diagonal pairs. The exact result is `x = y ∧ r x x = true`. |

```sh
lake build --wfail +Silmaril.Logic.Lem.Indreln +Silmaril.Logic.Lem.Indreln.Examples.Thms
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Indreln +Silmaril.Logic.Lem.Indreln.Examples.Thms'
```

[declaration]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L1072-L1073
[parser]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L758-L799
[types]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1913-L1955
[backend]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L3448-L3462
[hol-reln]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L1277
[isabelle]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L1015
[even]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/indreln.lem
[arith]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/indreln2.lem
[tc]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_defs.lem
