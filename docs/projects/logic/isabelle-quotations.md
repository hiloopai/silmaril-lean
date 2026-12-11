# Quote Isabelle/HOL terms and Pure judgments in Lean

Import [`Isabelle.HOL.Quotation.Thms`][thms] and open its notation scope.
Choose the result at the quotation boundary. All three entry points use
the same grammar, lexical scope and HOL formation rules.

| Entry point | Object expression of HOL type `A` | Pure proposition |
| --- | --- | --- |
| `isa_deep%` | `HOLLight.Checked S.sig Γ A` with fields `term` and `typing` | A formula with its well-formedness proof, a `Pure.Sentence S` when `Γ = []` |
| `isa_shallow%` | A Lean function of model and environments, `HOLLight.Shallow.Term S.sig Γ A` | A Lean predicate, `HOL.Shallow.Proposition S Γ` |
| `isa%` | `HOLLight.Shallow.Quote` with an evaluation proof | `HOL.Shallow.Quote` with a satisfaction proof |

## Try both backends

Save this block as a Lean file in the Lake project. The first example
equates the two results. The second identifies the function that the
shallow backend builds.

```lean
module
import Silmaril.Logic.Isabelle.HOL.Quotation.Thms

open Silmaril.Logic Silmaril.Logic.Isabelle
open scoped Silmaril.Logic.Isabelle.HOL.Quotation

universe u
variable (S : Institution.Metatheory.HolSig)

def applyDeep := isa_deep%[S | λf :: bool ⇒ bool x :: bool. f x]
noncomputable def applyLean := isa_shallow%[S | λf :: bool ⇒ bool x :: bool. f x]

example : (applyDeep S).denote.{u} = applyLean S :=
  HOL.Quotation.denote_eq isa%[S | λf :: bool ⇒ bool x :: bool. f x]

example : applyLean.{u} S = fun _ _ _ _ f x => f x := rfl

def rule : Pure.Sentence S :=
  isa_deep%[S | ⋀p :: bool. p ⟹ p = True]

example (M : HOLLight.Model.{u} S.sig) : Pure.Valid (HOL.expand M) (rule S) :=
  ((isa%[S | ⋀p :: bool. p ⟹ p = True]).valid_iff M).mpr fun _ _ _ p hp =>
    (HOLLight.Carrier.truth_eq p _).mpr ((HOLLight.Carrier.eq_truth_iff p).mpr hp)
```

## Names, types and splices

Each quotation starts with `[S | …]`. The optional bound context and
free declarations have the form `[S, Γ; f :: A := n, x :: B := m | …]`.
The default context is `[]`. Parenthesize compound Lean expressions for
the signature, context or indices.

* Types are `bool`, `ind`, `#n` for a numbered type variable,
  `A ⇒ B` for functions, parentheses, or `‹A, wf›` for a Lean
  `HOLLight.Ty` with evidence of `A.WellFormed S.sig.tyOps`. Arrows
  associate to the right. Write `(#0).` or `#0 .` before a binder dot
  so Lean does not read the dot as part of a numeral.
* Each binder takes one or more typed groups. In `λx y :: A z :: B. t`,
  both `x` and `y` have type `A`, and `z` is the innermost name.
  The nearest binder wins, then a declared free name, then `True`
  or `False`. Unknown names and duplicate free declarations fail.
  Lean macro scopes are part of name identity.
* A free name denotes a pair of a natural number and a HOL type.
  Assigning two names the same pair aliases them. `PROP n` selects
  the Pure parameter `π n` by numeral. The type, object and proposition
  indices belong to separate environments.
* `‹q›` splices a certified object quotation. `PROP ‹q›` splices a
  certified Pure quotation. The Lean expression `q` is resolved in
  the caller's scope and must typecheck in the ambient `Γ`. Each new
  binder shifts the representative and drops its own value from the
  shallow environment. To refer to a new binder, use its quoted name.
  Use `HOLLight.Shallow.Quote.user` for declared constants and
  `HOLLight.Shallow.Quote.ofChecked` for already typed deep terms.

Append these examples to the previous file.

```lean
def fixed (n : Nat) : Pure.Sentence S :=
  isa_deep%[S; f :: #0 ⇒ #0 := n | ⋀x :: (#0). PROP 2 ⟹ f x ≡ x]

example (M : HOLLight.Model.{u} S.sig) (ρ : HOLLight.TypeValuation.{u})
    (ν : HOLLight.FreeEnv M ρ) (π : Nat → Prop) (n : Nat) :
    Pure.Holds (HOL.expand M) ρ ν π HOLLight.BoundEnv.empty (fixed S n).val ↔
      ∀ x, π 2 → ν n (.arr (.var 0) (.var 0)) x = x :=
  HOL.Quotation.holds_iff isa%[S; f :: #0 ⇒ #0 := n | ⋀x :: (#0). PROP 2 ⟹ f x ≡ x]
    (HOL.expand M) rfl ρ ν π HOLLight.BoundEnv.empty

example (x : HOLLight.Shallow.Quote.{u} S.sig [.bool] .bool (fun _ _ _ η => η 0 .bool rfl)) :
    isa_shallow%[S, [HOLLight.Ty.bool] | λx :: bool. ‹x›] =
      fun _ _ _ η _ => η 0 .bool rfl := rfl
```

## Precedence and the two proposition types

The table runs from tightest to loosest. Parentheses group any expression.

| Syntax | Meaning and grouping |
| --- | --- |
| `f x y` | Curried application, left |
| `x = y`, `x ≠ y` | Boolean equality at any object type, left for `=`, non-associative for `≠` |
| `¬p` | Boolean negation, so `¬x = y` means `¬(x = y)` |
| `p ∧ q` | Conjunction, right |
| `p ∨ q` | Disjunction, right |
| `p ⟶ q`, `p ⟷ q` | Boolean implication and Boolean equality, right |
| `∀x :: A. p`, `∃x :: A. p`, `if p then t else u` | Object quantifiers and conditional |
| `Trueprop p` | Judge one Boolean |
| `λx :: A. t` | Object abstraction |
| `s ≡ t` | Pure equality, non-associative |
| `P ⟹ Q`, `⟦P; Q⟧ ⟹ R` | Pure implication, right. The list expands to `P ⟹ Q ⟹ R`. |
| `⋀x :: A. P` | Pure universal closure over an object variable |

A top-level Boolean stays an object term. Use `Trueprop` for a judgment.
Operands of `⟹` and the body of `⋀` implicitly judge object Booleans.
Thus `Trueprop (p ⟶ q)` has one judgment and `p ⟹ q` has two.
With two object operands `≡` builds `Pure.Formula.eq`. With two
propositions it builds `propEq`, interpreted as Lean equivalence.
Mixed operands fail. Object operators never consume Pure propositions.

## What the kernel checks

[The HOL backend][notation] composes the existing certified constructors,
including [`Native.andQuote` and `Native.ifQuote`][native]. The shallow
result takes the Lean function or predicate from the certificate's type.
Deep elaboration reduces the projections so ordinary syntax trees can be
compiled without evaluating noncomputable model operations. A splice may
fix the model universe. Deep elaboration defaults an unconstrained model
universe to zero.

* [`denote_eq`][thms] gives equality of functions over every HOL model,
  type valuation, free assignment and bound environment. Evaluation
  uniqueness identifies the deep denotation with the native value.
* [`holds_iff`][thms] additionally takes a proposition assignment and
  requires `N.judge = HOLLight.Carrier.Truth`. This is definitional for
  `HOL.expand M`. Both [HOL presentations][hol] characterize their
  models by this equation. Unrestricted Pure permits other judgments.
* Quotation establishes formation and meaning. Proving a judgment valid
  requires a separate argument. The certificate works with `valid_iff`
  and [`Native.sound`][native] under the latter's derivation and
  premise hypotheses.

The [regressions][examples] check exact trees against the older scoped
macros and the native extensionality rule. They also check nested
higher-order meanings, shadowing, both kinds of open splice, malformed
input, type errors and transitive Lean axioms. Build them with

```sh
lake build --wfail +Silmaril.Logic.Isabelle.HOL.Quotation.Examples
```

## Extend the notation

[The shared grammar and expansion][frontend] import no HOL theory.
A Lean macro returning `isaExpr` or `isaType` can introduce derived
syntax at any depth. For example, append this abbreviation to the file.

```lean
local macro "atBoth" f:isaExpr:max : isaExpr =>
  `(isaExpr| ($f True) ∧ ($f False))

def both := isa_deep%[S | λp :: bool ⇒ bool. atBoth p]
```

For a new interpretation, pass a factory for `Isabelle.Quotation.Backend α`
to `Isabelle.Quotation.expand`. The factory receives the signature and
ambient context as Lean syntax. Choose the type information `α`, operations,
judgment, weakening and final result. The [local dialect example][examples]
overrides only `typeName` on the HOL backend and uses `elabDeep` to keep
deep output executable. A new interpretation needs its own formation
and correspondence evidence.

The optional [Isabelle/FOL backend](isabelle-fol-zf.md#quote-a-first-order-formula)
uses this interface to produce native first-order formulas. Its worked
example relates quantifier order to derivability and model satisfaction
under `FOL.axioms`.

## Source and limits

The notation follows the Unicode mixfix declarations in Isabelle2026
[`HOL.thy`][source-hol] and [`pure_thy.ML`][source-pure], including
Isabelle's left-associative input convention for `=`. The
[release source archive][release] has SHA-256
`87941c6111a3a1bca585e3d8c68959882f2141c2baa3d33a699fc554f8008104`.

This is a Lean quotation language. The header, indexed variables,
typed groups and splices are local conventions. Use Unicode symbols
directly. There is no Isar parser, ASCII symbol translation, Isabelle
type inference, overload resolution, sort checking or proof replay.
The kernel checks each expansion and its certificate. The parser and
its agreement with Isabelle's full grammar are outside these theorems.

[frontend]: ../../../Silmaril/Logic/Isabelle/Quotation/Defs.lean
[notation]: ../../../Silmaril/Logic/Isabelle/HOL/Quotation/Notation.lean
[thms]: ../../../Silmaril/Logic/Isabelle/HOL/Quotation/Thms.lean
[examples]: ../../../Silmaril/Logic/Isabelle/HOL/Quotation/Examples.lean
[native]: ../../../Silmaril/Logic/Isabelle/HOL/Native/Thms.lean
[hol]: isabelle-hol.md
[source-hol]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/HOL/HOL.thy
[source-pure]: https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src/Pure/pure_thy.ML
[release]: https://isabelle.in.tum.de/website-Isabelle2026/dist/Isabelle2026.tar.gz
