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

## Scope and checks

The two separations refute unqualified identifications with the named
legacy relations. They do not decide the converse for the paper’s rules
or identify the two extended theories on all graphs. See also the
[lexical presentation][lex], the [syntax and semantics bridge][bridge]
and [purity in EEC†][purity]. Equational purity here does not characterize
all semantically pure maps or graded uniformity.

```sh
lake build --wfail +Silmaril.SSA.NativeEquations.Thms
make check CHECK_TARGETS=+Silmaril.SSA.NativeEquations.Thms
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
