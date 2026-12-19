# A changing write across one-cell havoc

**An enclosing allocation suffices for exchange.** For a destination
owned on entry, 0→1 exchange is equivalent to a single equation
over two cells with initial contents zero.
Derivability of that equation remains open.

[**Neel Krishnaswami**][notice] wrote *ssa-v2*, its concurrent
calculus, standard heap and semantic proofs. See
`notes/concurrent/equations.md` §§4.7–4.8 and L1 in
`notes/concurrent/theorems.md` at
`80df7eaef18731316a51ccf036a32b6eb662b033`. His later
[`notes/concurrent/current-model.md`](../current-model.md) at
`1eabe0e321b0c303a8405ad3c13431e4d40012a0` supplies background.
The [definitions][defs] and [theorems][header] here are
independent Silmaril work on the original calculus.

## Which rules and guards?

Use an infinite address type with decidable equality. The original
`lean/SSA/Conc/Rules.lean` supplies all 116 constructors of
[`Ref.CDer`][rules] for region and label typings and equations.
[`Conc/EqLaw.lean`][laws] supplies 34 law constructors, including
signature instances. Flag `true` admits all 15 thread and lock laws.
Every derivability result here also works at `false`. Keep
`Std.specs`, `Std.eff` and all twelve [`Std.ax` heap schemas][table].
Neither exchange nor absorption of general havoc across a primitive
is added as a law.

The 123 constructors of [base `Ref.Der`][base] govern a different
judgment. This argument uses no [base lowering](base-heap-ghost-lowering.md)
or [S8 scheduler simulation](partial-outer.md). It does not require a
total suffix, nor does it prove exchange from endpoint typings alone.

## The test

Let `H` exhale and refill `x ↦ −`. Let `W(v)` write `v` on `y`.
Start with exactly `x ↦ 0 ∗ y ↦ 0`, so the addresses are distinct.
Return unit, promising only `x ↦ − ∗ y ↦ −`.

```text
W(1) H W(0) return ()   =?   H return ()
```

- `binary_iff` says this one equation over two address variables is
  equivalent to exchange for both 0→1 and 1→0 in every caller context.
- `schema_iff` replaces the 1 by a free word. This single equation
  characterizes exchange with arbitrary old contents and any pure
  write argument, including pointer values. Both schemata admit any
  concurrent remainder `F` and a suffix partially typed at
  `liftA (ptAny x ∗ Post) ∗ F` under the unit response binder.
  The binary case specifies the old word on y. The general case
  uses the declared write precondition. Weaken x and F under the binder.
- `typed` checks both programs. `pools` proves open standard pool
  equality even for unknown initial contents on x. It gives no syntactic
  derivation of the displayed equation.

To recover arbitrary contents on x, prefix the equation with a write to
x. Move it past the separate write on y and erase it against havoc on x.
Append a write to y by stoup substitution. Overwrite and write-same
eliminate the restoration, exposing the exchange test. The
[response reduction](havoc-derivations.md#reducing-the-remaining-cases)
installs the caller's frame and suffix. Composition via zero handles any
old and new words, and existential elimination opens an unknown old word.

## The last reset

For finite straight-line histories of `W` and `H`, `History.normalize`
keeps the final word and the word at the last reset, if any. Overwrite
eliminates adjacent writes. The earlier [absorption law](havoc-derivations.md#one-named-cell)
eliminates earlier resets. This derivation needs no exchange premise.

Suppose both histories reset and finish with the same pure word `z`.
Let `v` and `w` be the words on y at their respective last resets.
At the unit exit above, `History.compare_iff` makes their derivable
equality **equivalent to exchange from v to w**. The initial exact
words are arbitrary. `History.compare` gives the forward construction
for any suffix partially typed at the final contents.

A relational observer may carry arbitrary history. `Respects` requires
invariance under every original derivation between unit-returning
histories at the given input and exit. Suppose this holds and only the
first history has an accepting run. By `Observer.loses_of_separates`, some run of
`W(v) H W(w)` can finish by `W(z)`, but **no** accepting completion
by `H W(z)` exists from that intermediate state. The proof uses the
two corresponding normalized histories. Thus `Observer.agrees` rules
out separation when reset at v and w always permits an identity
transition on the entire auxiliary state. These are necessary
constraints on a model. No separating model is asserted.

## What allocation changes

In `fresh`, the program allocates y with an initial word and then
writes a second word. Both words may use the outer parameters.
The reset predicate need only entail `ptAny x`. Move allocation
across the reset, fuse the write into its initializer, and reverse
the two moves. This derives all three placements under allocation.
The suffix is partially typed at the reset part, updated cell and
remainder. It may return y to the caller. For `ptAny x` and no extra
remainder, `fresh_visit` also erases a restoring sequence.
Neither proof cancels the allocating prefix. General precise predicates
and binary choice have separate [refill obligations](unbounded-removal.md).

## Client

The direct 0→1 equation and the restoring test are equivalent even
when the exit promises no particular contents.

```lean
module

import Silmaril.SSA.WriteExcursion.Thms

open SSA SSA.Std SSA.Ref SSA.WriteExcursion

example {A : Type} [Infinite A] [DecidableEq A] {Γ : Ctx sig}
    (x y : Key Γ) (b : Bool) :
    CDer (specs A) (eff A) (ax A)
      (.eqReg b (retTy (owned x y))
        (reset x (put y (numT 1) done)) (put y (numT 1) (reset x done))
        (start x y (numT 0) (numT 0))) ↔ Test A b x y (numT 0) (numT 0) (numT 1) :=
  (History.compare_iff (h := .havoc (.store (numT 1) .stop))
    (g := .store (numT 1) (.havoc .stop)) (z := numT 1)
    (v := numT 0) (w := numT 1) rfl rfl (numT 0)).trans (test_iff _).symm
```

The [named client](../../../../tests/ssa/WriteExcursion/Client.lean) checks
inhabited entry, a literal change, return of the new address, histories
with a common final store and the observer criterion. Run from the project root.

```sh
lake build --wfail +Silmaril.SSA.WriteExcursion.Thms
lake env lean -DautoImplicit=false -DwarningAsError=true tests/ssa/WriteExcursion/Client.lean
lake env leanchecker --fresh Silmaril.SSA.WriteExcursion.Thms
lake env lean --run tests/ssa/krishnaswami/ClosureAudit.lean 0 WriteExcursion
```

[notice]: ../../../../NOTICES/KrishnaswamiSSA/README.md
[defs]: ../../../../Silmaril/SSA/WriteExcursion/Defs.lean
[header]: ../../../../Silmaril/SSA/WriteExcursion/Thms.lean
[rules]: ../../../../Silmaril/SSA/Krishnaswami/Conc/Rules/Thms.lean
[laws]: ../../../../Silmaril/SSA/Krishnaswami/Conc/EqLaw/Thms.lean
[table]: ../../../../Silmaril/SSA/Krishnaswami/Std/AxAgree/Defs.lean
[base]: ../../../../Silmaril/SSA/Krishnaswami/Ref/Sound/Defs.lean
