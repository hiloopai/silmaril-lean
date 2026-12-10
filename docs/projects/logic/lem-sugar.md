# Higher Lem expressions

[The public API](../../../Silmaril/Logic/Lem/Sugar.lean) lowers higher Lem
expressions into the existing rank-one Core. Import `Silmaril.Logic.Lem.Sugar`
and open `Silmaril.Logic.Lem`.

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Lem.Sugar +Silmaril.Logic.Lem.Sugar.Tests +Silmaril.Logic.Lem.Sugar.Adapter.Tests +Silmaril.Logic.Lem.Sugar.Examples.Thms"
python3 -B tests/lem/sugar.py
```

The optional [pinned replay][replay] links all fifteen original definitions
from `test48` through `test62` in [`basic_exprs.lem`][basic]. It supplies
Boolean signatures and conjunction. Its [fixture][fixture] interprets
numerals only at a checked `nat` type and instantiates the unused binder
in `test58` at `bool`. Twelve claims and sixteen membership probes check
the designated Core runtime for each of the HOL and Isabelle targets.
On both targets, the [standard file linker][unified] also runs the original
module and tests 1–4 and 6 from [`do_notation.lem`][blocks]. The fixture
supplies a `maybe` declaration, `Num.Numeral` and `Num.NumAdd` instances at
`nat`, and signatures for tests 2, 3, 4 and 6. The first four results are
`Just 4`, `Nothing`, `Nothing` and `Just 3`. Test 6 applied to `M.return`
and 3 gives `Just 10`. The original test 5 is rejected. Annotating its
two overloaded numerals exposes a refutable pattern. Replacing that
pattern with a wildcard gives `Just (1,1,1)`. Three further claims check
constructor patterns over empty and inhabited domains after a typed import.
A list monad test infers the types of unannotated numerals in a pair
from the result. It shadows a Boolean with a natural number and checks
the list `[1,3,1,2,2,2]`.

## File linker

```lean
import Silmaril.Logic.Lem.Sugar
open Silmaril.Logic.Lem

def collections := Sugar.Adapter.standard .hol (Sugar.Sets.realizes_bind Core.TypeModel.unit)
def inputs : Elaboration.Sources :=
  [("b.lem", "import A assert p : exists (x IN A.s). x"), ("a.lem", "let s = {true}")]

def checkInputs := (Elaboration.linkSourcesWith _ _ collections.hooks inputs).map
  fun d => d.development.claims.map Elaboration.Claim.run
```

The [kernel-checked examples][proof] prove success and `[true]` for these files.
They also prove that the exported definition `every p = forall n. p n` returns
true exactly when `p n` is true for every natural number. In the executable
component, `Examples.bounded` proves that a parsed `forall (x IN {a;b;a}). p x`
holds exactly when `p a` and `p b` hold, for arbitrary naturals and predicates.
`Examples.pairs` proves that the following definition links and returns
`[f [] b, f [] false, f [] b]` for arbitrary `f` and `b`. The element
determines the type of the empty lists. Occurrences of `b` in the domain
refer to the outer parameter. The inner `b` ranges over the second components.

```text
let seq (f:list nat -> bool -> nat) (b:bool) =
  [f xs b | forall ((xs,b) MEM [([],b);([],false);([],b)]) | true]
```

* [`Sugar.Adapter.standard` and `logical`][standard] are
  `Elaboration.Adapter` components. Use `Adapter.combine` at a common target
  and type model, or supply a `Component` with `Rules.Included` and a faithful
  inclusion of the seed. `linkAfter` continues from checked imports.
* Use `I.bind Sugar.Sets.head Sugar.Sets.meaning` with
  `Sugar.Sets.realizes_bind I`, or supply `Sugar.Sets.Realizes D` for a shared
  carrier model. The linker exposes the nominal type `set a`. A certified
  codec converts between this type and the internal predicate `a → bool`.
  Function application to a set and an `IN` restriction over a function both
  fail. The adapter uses the world's existing data and list operators.
* `standard` iterates lists and inline set literals at any element type.
  It builds first-class sets over `bool`, `nat` and their nested lists and
  products. A typed empty set works at any type. Unrestricted quantification
  and `IN` over a set variable require `bool` or a product of Booleans,
  since a characteristic predicate carries no enumeration of its members.
  `logical` adds full quantification and equality at arbitrary types. It is
  noncomputable. Both preserve the linked definition of ordinary Boolean calls.
  Jointly inferable lists can use the native rules, including generalization of
  `[]`. A later element can constrain an earlier empty or overloaded element.
* `Profile.resolver` supplies the pattern resolver. The default supports
  built-in patterns and rejects constructors without a certified view.
  A combined policy can fix extra constructor evidence in `Profile.views`.
  Its `hooks` provider can populate `Kit.views?` and the shared pattern
  observations alongside the ordinary `worldKit` inclusions.
  `Profile.hints` can supply monotypes by name and location. The
  [inference pass][hints] reserves a variable for each whole domain element
  or action payload in source order. Tuple, alias, list and constructor
  patterns relate component types to that variable. Domains are resolved
  in successive scopes. The normal child checker and pattern resolver
  verify each proposed monotype. Unsolved variables are never defaulted.
* Do modules must export a unary type `t`. The default checks `t 'a`
  with the common signature checker in the module's own namespace.
  A custom `Profile.monadType?` must provide the same `TypeIn` evidence.
  `Profile.exports` identifies both published operations and their schemes.
  Inverting the source judgment with `Profile.fromDo` gives that evidence,
  the result type and the ordered `Source.DoOf` derivation. The [file
  regressions][tests] compose the datatype, pattern and sugar components.
  They define list and Maybe monads in source, import them through aliases
  and check that later shadowing cannot change an earlier type expansion.
  Uses in later actions and in the result can determine an earlier
  payload. Each occurrence of a shadowed name has its own slot.

## Correctness across files

The [source rules][rules] require each child in its actual lexical context.
`Sugar.Adapter.Used` records its syntax, ordered names, types and term.
`Checked.meaning` proves that all those premises have linker derivations
and that the term's entire evaluation graph agrees with `Expr.Denotes`.
The rule-level version is `Step.meaning`. Neither theorem assumes the
adapter returns a particular result.

For sets, comprehensions, quantifiers and do, `Sugar.Adapter.origin`
inverts any ordinary `Elaboration.Lowers` derivation under the standalone
policy with any primitive basis. `origin_of_governed` gives the same result
for a combined policy that admits only sugar steps on those four forms.
Import `Silmaril.Logic.Lem.Sugar.Adapter.Composition.Thms` for
[`Governed.withPatterns`][composition], which proves this condition for
the datatype, pattern and sugar components used by the do regressions.
`Governed.union` composes these proofs. Inversion recovers the original
world, value relation and premises in the final world. `Meaning.transport` gives the
same graph after any checked world extension, both in the designated
runtime and in its induced sorted HOL model. See the [theorem headers][thms].

An inline `IN {e₁; …; eₙ}` checks each element in the preceding scope.
`Source.SetDisplay` permits parentheses, blocks and matching ascriptions.
Each occurrence contributes its checked term. `Domain.finite` specifies
membership by existence of such a term with the requested value. Its fold
needs neither equality nor enumeration of the entire type.
[`Expr.quant_finite_iff` and `Expr.image_finite_iff`][finite] identify the
results with the independent quantifier and image rules on a characteristic
set whenever that interpretation is available. They allow duplicate input
values, failed patterns, arbitrary guards and dependent inner domains.

## Single-expression API

* `Sugar.Source.handles` identifies the supported forms. `Source.synth`
  accepts an optional result hint. `Source.synthWith` also accepts a list
  of optional input monotypes in binder order. `Source.check` enforces
  the result type. All return a derivation of `Source.From`, whose rules
  are independent of the hints.
* `Sugar.lower` returns a typed term with `Source.Implements`. Its witness
  connects the original syntax and the independent value relation.
* `Source.linkedRecur` adapts the recursive linker callback to nearest-first
  pattern locals, retaining the lowering derivation at each child. The
  source rules are parameterized by that child judgment. `Source.lookupMonad`
  resolves the module and its values using a supplied unary type table.
* `Expr.lower_iff` relates Core evaluation to `Expr.Denotes` at **every**
  parameter assignment and environment. `Expr.recheck_iff` characterizes
  reconstruction through rank-one inference after erasing type arguments.
  `Expr.hol_eval_iff`, `Expr.represents_eval_iff` and `Expr.isabelle_eval_iff`
  transfer the graph to the existing induced interpretations. The latter
  two use the respective layout and environment correspondences.

## Semantics and scope

The reference is [Lem at 3802cb04b53d][lem]. The [expression checker][check],
[binder checker][binders] and [implicit name collector][names] distinguish
the following forms.

| Source | Meaning in the total logical model |
| --- | --- |
| `[x; y]` | A list in written order, including duplicates. |
| `{x; y}` | The Boolean predicate true precisely at either value. |
| `[e \| forall (p MEM xs) … \| g]` | Nested right folds, first binder outermost. Every occurrence contributes an ordered segment, empty on a pattern miss or false guard. |
| `{e \| forall … \| g}` | Existential image over all matching assignments satisfying the guard. Ranges may mix `IN`, `MEM` and unrestricted names. |
| `{e \| g}` | Bind distinct unshadowed syntactic candidates from **e** in lexical order. Predicate-only names cannot introduce bindings. A nested implicit set has its own names. |
| `forall … . p`, `exists … . p` | All or some matching assignments satisfy the body. Empty ranges and failed matches use true for the universal and false for the existential. |
| `do M p <- a; … in r end` | Apply `M.bind` to each action and the continuation over its pattern names. Return the last monadic expression unchanged. |
| Standard [Bool calls][bool] | Saturated `not`, `&&`, `\|\|`, `-->`, `<->` and `xor` lower to conditionals when their resolved identities belong to the standard module. |

A restriction or action sees earlier bindings and the enclosing scope. The
element and guard see all bindings. Duplicate names within a quantifier or
comprehension are errors. Successive do lines may shadow names. List
comprehensions require explicit `MEM` binders. See the reference
[fold][fold], [restriction][restr] and [do][do] translations, and the
[dependent collections][collections] and [monad examples][blocks].

## Hypotheses and limits

The model must agree with the linked Core data and list operations. Pattern
tests and selectors carry the existing resolver's laws. The general predicate
representation uses the full universal quantifier from `Indreln.Compile`.
In the full model, equality also follows by quantifying over Boolean predicates.
`EqualityAt` can instead use a certified binary test. The nominal set model
provides natural equality. Booleans have truth tables, products compare
both projections and lists use the existing fold and selectors to compare
successive heads and check both lengths. `eval_singleton` proves the test
at every environment. The [unbounded example][proof] proves
successful parsing and lowering and membership of every natural number.

The single-expression caller supplies the child judgment, name resolution
and type information. Its default predicate representation erases the
distinction between sets and functions. Choose `.nominal` to retain that
distinction, as the file adapter does. Lem's [`SetType`][setclass] has an
element comparison method for OCaml and Coq. These logical rules make
no claim about that method or external instance selection. The hint pass
does not infer through record or vector patterns. A polymorphic application
with an overloaded argument can require an annotation even when its
result type is known. A monad must supply unary `t` and the full schemes
of `return` and `bind`.
The [datatype adapter][types] publishes checked declarations and transparent
aliases for signatures. Both bind parameter orders are checked. An undetermined
payload or a refutable do pattern is rejected. No monad laws are assumed.

The proofs concern total values in the indicated models. They do not
establish operational behavior of partial functions, compiler equivalence,
or acceptance by every [external backend][targets].

[lem]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
[check]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1411-L1553
[binders]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1557-L1613
[names]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/ast_util.ml#L62-L204
[bool]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem
[fold]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L252-L386
[restr]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L677-L722
[do]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L1099-L1115
[targets]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/target_trans.ml
[collections]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/exps.lem#L54-L79
[blocks]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/do_notation.lem
[proof]: ../../../Silmaril/Logic/Lem/Sugar/Examples/Thms.lean
[standard]: ../../../Silmaril/Logic/Lem/Sugar/Adapter/Standard.lean
[unified]: ../../../Silmaril/Logic/Lem/Standard/Defs.lean
[hints]: ../../../Silmaril/Logic/Lem/Sugar/Adapter/Hints.lean
[tests]: ../../../Silmaril/Logic/Lem/Sugar/Adapter/Tests.lean
[types]: ../../../Silmaril/Logic/Lem/Datatype/Adapter/Defs.lean
[rules]: ../../../Silmaril/Logic/Lem/Sugar/Source/Defs.lean
[thms]: ../../../Silmaril/Logic/Lem/Sugar/Adapter/Thms.lean
[composition]: ../../../Silmaril/Logic/Lem/Sugar/Adapter/Composition/Thms.lean
[finite]: ../../../Silmaril/Logic/Lem/Sugar/Thms.lean
[setclass]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L258-L269
[replay]: ../../../tests/lem/sugar.py
[fixture]: ../../../tests/lem/Sugar.lean
[basic]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_exprs.lem#L86-L103
