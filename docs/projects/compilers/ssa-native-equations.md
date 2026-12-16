# Native equations and Neel Krishnaswami’s inherited SSA equality

**Neel Krishnaswami** wrote *ssa-v2*, including the calculi, translations
and equations used here. See the [source and permission notice][notice]
for revision `80df7eaef18731316a51ccf036a32b6eb662b033` and third-party
attribution. This page concerns `notes/ssa.md` §5 item 3, the converse
of (E3), and `notes/lambda-iter-and-eec.md` §7 item 1, the class of
maps allowed in uniformity. The paper under discussion is Jad Ghalayini
and Neel Krishnaswami’s [*The Denotational Semantics of SSA*][paper].

These comparisons and proofs are new Silmaril work. Neither Krishnaswami’s
rules nor Isotope’s [native theories and countermodels][native] are changed.
Import [`Silmaril.SSA.NativeEquations.Thms`][api]. Names below are in
`SSA.NativeEquations` unless qualified.

## Which native equations?

The answer depends on the precise native relation. Each row compares
the same opcode carrier, input and output types, bound slots and order of
local jumps. All instructions in the two counterexamples are effectful.

| Typed pair | Inherited λ_lab | Legacy native relation | Extended native relation |
| --- | --- | --- | --- |
| [`Abort.separation`][abort], direct and sequenced empty elimination | Equal at any chosen unit exit | LetIter `LocallyNameless.Equiv false` separates | `LocallyNameless.AbortEquiv false` equates |
| [`Entry.separation`][entry], move the entry let across a two-label table | Equal | LambdaSSA `Region.Paper.Eqv` separates | `Complete.Eqv` equates |

* The abort signature is indexed by Booleans. Both operations take unit
  and return empty. Both closed unit computations call opcode `true`.
  The source law is `SSA.Eqv.abort_bind` in `lean/SSA/Iter/Eqv.lean`.
  With a pure scrutinee even historical LetIter has
  `equiv_let_abort_of_pure`. The countermodel needs an effectful one.
* The table has one unit input, two unit locals and one unit exit.
  `Entry.edges` checks that both tables forward slot zero along 0 → 1 → 2.
  `SSA.Rgn.wh_let` in `lean/SSA/Lex/WhereLaws.lean` lifts weakening
  past each block argument. The native diagnostic marks the request
  followed by both transfers inside the same table. Moving the request
  outside preserves the returned unit and removes the mark.

## Reflection and uniformity

[`send_iff`][exits] holds for any signature, context and **fixed**
exit `x`. Strictly evaluate a term, then jump to `x` with its result.
Inherited equality between two such regions is equivalent to the full
λ_iter equation between the terms. This works with recursion and repeated
exit types. The reverse proof substitutes a record with the identity
continuation at `x`. One of the given computations fills the other
positions. Krishnaswami’s `SSA.Eqv.iff_C` in
`lean/SSA/Trans/Equivalence.lean` then cancels the continuation.

The [uniformity rules][uniformity] use a strict commuting square. On one
path run the old step and change state only on a repeat. On the other
path change state first and run the new step. A state change equal to
a syntactically pure representative suffices. Only that representative
is substituted. The original map is sequenced in the conclusion.

* `inherited_uniformity` accepts an inherited equation at any fixed exit
  for the square and yields one at any fixed result exit.
* `Native.exact_uniformity` uses exact LetIter equality throughout.
* `Native.repaired_uniformity` allows both the representative proof and
  the square to use abort sequencing. It normalizes the entire square
  before applying the exact rule. The native results allow arbitrary
  type formers, free and bound contexts, and primitive purity tests.

## A converse for effectful and cyclic regions

Write `P` for any set of pure names and `E` for any set of effectful
names, both in Lean’s `Type`. Every instruction has type 1 → 1.
[Words.sig][words] uses these two sets directly. Native opcodes are
`P ⊕ E`. Local instances `Words.types` and `Words.effects` supply the
same endpoints and Boolean purity flags. The tag disambiguates names
even when the sets coincide.

Start with no input, evaluate a finite list of calls in order and
discard their unit results. Either return unit or pass it forever
around a silent self-loop. For example, insert a pure call between
requests A and B before looping. The inherited and LetIter theories
allow that insertion, but they cannot reverse A and B or drop A.
Even though the loop never returns, its preceding requests are visible.

Use the following criteria for **arbitrary derivations between these
endpoints**. All rows require the same return or divergence bit.

| Relation | What must match | Theorem in `Words` |
| --- | --- | --- |
| Inherited, computation at any fixed unit exit | Ordered effectful subsequence | [`inherited_iff`][word-laws] |
| Exact and abort-extended LetIter, purity test `false` | Ordered effectful subsequence | [`inherited_iff_exact`, `inherited_iff_repaired`][word-laws] |
| Inherited, directly on the one-exit lexical CFG | Ordered effectful subsequence | [`lexical_iff`][regions] |
| Independent `SSA.LexEquations.RegionEq` on that CFG | Ordered effectful subsequence | [`lexical_reflection`][regions] |
| Native LambdaSSA `Paper.Eqv` and `Complete.Eqv` | Entire opcode list | [`paper_iff`, `complete_iff`][regions] |

The lexical CFG has no expression iteration. [`selfLoop_eqv`][regions]
uses Krishnaswami’s `SSA.Ord.wh_loop` in `lean/SSA/Ord/Strict.lean`
to justify the replacement of the iterator by a local label. It works
for arbitrary state and result types and effectful initializers.
`lexical_reflection` reconstructs the equation in the paper fragment
by pure let-β and congruence, without an inherited premise in the rules.

LambdaSSA’s `Complete.Valid` permits every opcode to denote an effect.
Its legacy subrelation also preserves validity. Thus even one declared
pure call separates the two spellings in the last row.
`Words.pure_separation` works with either tail.
`Words.raw_agreement_iff` characterizes agreement for all such inputs
by emptiness of `P`. With mixed effects, first erase the pure calls using
`visible`. Then `lexical_iff_complete_visible` and
`lexical_iff_paper_visible` compare in both directions on the original
opcode carrier. Erasure here uses the unit endpoints and unused results.

## A countermodel to unrestricted uniformity

In [`Words.square` and `Words.native_square`][feedback] both steps repeat
their unit input. Any word can serve as the state change in the strict
square. Either path executes the word once and repeats. The proposed loop
equation would equate a silent self-loop with one that executes the word
before looping.

* `conclusion_iff`, `exact_conclusion_iff` and `repaired_conclusion_iff`
  prove that conclusion **exactly when the effectful subsequence is empty**.
* `purity_agrees` and `repaired_pure_iff` identify this condition with
  native syntactic purity and the existence of pure representatives in
  the two equational theories on these state changes.
* `request_counterexample` specializes to one effectful request.
  Its tree has a node above bottom. The silent loop denotes bottom.

## Requests inside the loop

[`loopCFG_eqv` and `loopCFG_iff`][loops] cover **any** Krishnaswami
signature, ambient context, initializer and step. The CFG evaluates the
initializer once and installs one local block. Its case sends a left
reply to the chosen outward exit and a right reply back to the block.
Weakening under the block argument preserves access to the ambient
variables. Equality of two such CFGs at the same result exit is
equivalent to the λ_iter equation between their loops, even at
different state types. This discharges the block equation in
`SSA.Ord.wh_loop` by projecting from the restricted exit record.

[Padding.native_agreement][padding] compares a change of state for
heterogeneous requests. Opcode `f` takes `X f` and returns either
a `Y f` or the next `X f`. In the padded loop the state type is
`X f × 1`. The loop projects before calling and repacks only on
repeat. The shared signature uses Krishnaswami’s type codes directly.
The native equation is Isotope’s `RequestFeedback.remove_unit`.
`Padding.square` proves the source premise for pure uniformity.
`Padding.remove_unit` gives the inherited CFG equation even for an
effectful initializer. The paired native example starts in input slot zero.

### A converse for branching, recursive requests

The [decision family][decisions] uses any test alphabet `E`. In every
presentation the opcode carrier is `Option E`, all calls are effectful
and have type 1 → 1 + 1. A round starts with `none`, whose reply is
discarded. Each internal node of a finite `Silmaril.ATree E Bool`
calls `some e` and chooses a child by the reply. A false leaf returns
unit. A true leaf transfers to the start of a new round.

For these closed, single-exit programs **all six relations agree**.
The criterion is equality of the finite annotated bodies, including
the order of the two children.

* [`Decisions.inherited_iff`, `inherited_iff_exact` and
  `inherited_iff_repaired`][decision-terms] compare inherited λ_lab
  equality with both LetIter relations.
* [`Decisions.lexical_reflection`, `inherited_iff_paper` and
  `inherited_iff_complete`][decision-regions] compare the independent
  lexical rules and both LambdaSSA relations. `isPaper` checks the
  absence of expression-level iteration in the lexical CFG.
* `interp_source`, `denote_native` and `evaluate_eq` identify the
  full action trees after tagging successful returns with exit zero.
  `run_map` changes the encoding of the result and the constant
  restart payload by naturality and pure uniformity.
* `run_injective` unfolds the loop once. A return leaf, a restart
  whose next event is `none`, and a test whose event is `some e`
  are distinguishable. Matching test nodes expose both continuations.
  Induction recovers the finite body even when no path terminates.

The reserved opcode is observable and must be disjoint from every test.
This proof does not erase it or infer unique round boundaries in
arbitrary unmarked loops. The [examples][checks] distinguish swapping
the retry arm and adding an action to a loop that never returns.

## Reusing the models

[`Continuous.Run`][continuous] gives a lawful native Elgot monad for
every Krishnaswami `SSA.ContMonad` in `lean/SSA/Dom/ContMonad.lean`.
`iter_at` identifies native iteration with indexed iteration at each
parameter. `repeat_bot` handles arbitrary pure transitions that always
repeat. [`Words.same_tree`][word-laws] compares the interpreters at
arbitrary environments using `lean/SSA/Tree/Basic.lean`. The necessity
proof reads back each action and the final return or bottom. Finite
successful returns alone would lose the entire prefix before divergence.

[`complete_erasure`][erasure] is a general invariant of
LambdaSSA `Complete.Eqv` over small free type codes. Supply a lawful
set-valued Elgot monad, compatible typed and erased instruction
interpretations, and an encoding of the input environment. The theorem
derives equality of the erased executions, including recursive CFGs.
In the separating LambdaSSA interpretation even a left opcode emits a
node. This interpretation is admissible for LambdaSSA validity. It
would violate the matched LetIter purity requirement.

## Scope and checks

The abort and table separations refute unqualified identifications with the named
legacy relations. They do not decide the converse for the paper’s rules
on arbitrary graphs. The two complete criteria cover the unit-call
sequences and the marked binary decisions above. For general types
and changing state, the one-block source reflection and the native
padding comparison do not give a general native completeness theorem. See also the
[lexical presentation][lex], the [syntax and semantics bridge][bridge]
and [purity in EEC†][purity]. Equational purity here does not characterize
all semantically pure maps or graded uniformity.

```sh
lake build --wfail +Silmaril.SSA.NativeEquations.Checks
make check CHECK_TARGETS=+Silmaril.SSA.NativeEquations.Checks
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[paper]: https://arxiv.org/abs/2411.09347v2
[native]: ssa-categorical-reflection.md
[api]: ../../../Silmaril/SSA/NativeEquations/Thms.lean
[abort]: ../../../Silmaril/SSA/NativeEquations/Abort.lean
[entry]: ../../../Silmaril/SSA/NativeEquations/Entry.lean
[exits]: ../../../Silmaril/SSA/NativeEquations/Exits.lean
[uniformity]: ../../../Silmaril/SSA/NativeEquations/Uniformity.lean
[lex]: ssa-lex-equations.md
[bridge]: ../ssa-krishnaswami-bridge.md
[purity]: ../../../Silmaril/SSA/ModelPurity/README.md
[words]: ../../../Silmaril/SSA/NativeEquations/Words/Defs.lean
[word-laws]: ../../../Silmaril/SSA/NativeEquations/Words/Thms.lean
[regions]: ../../../Silmaril/SSA/NativeEquations/Regions/Thms.lean
[continuous]: ../../../Silmaril/SSA/NativeEquations/Continuous/Thms.lean
[feedback]: ../../../Silmaril/SSA/NativeEquations/Feedback/Thms.lean
[erasure]: ../../../Silmaril/SSA/NativeEquations/Regions/Model.lean
[loops]: ../../../Silmaril/SSA/NativeEquations/Loops/Thms.lean
[padding]: ../../../Silmaril/SSA/NativeEquations/Padding/Thms.lean
[decisions]: ../../../Silmaril/SSA/NativeEquations/Decisions/Defs.lean
[decision-terms]: ../../../Silmaril/SSA/NativeEquations/Decisions/Terms.lean
[decision-regions]: ../../../Silmaril/SSA/NativeEquations/Decisions/Thms.lean
[checks]: ../../../Silmaril/SSA/NativeEquations/Checks.lean
