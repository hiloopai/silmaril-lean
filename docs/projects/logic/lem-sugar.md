# Higher Lem expressions

[The public API](../../../Silmaril/Logic/Lem/Sugar.lean) lowers one parsed expression
to the existing rank-one Core. Import `Silmaril.Logic.Lem.Sugar` and open
`Silmaril.Logic.Lem`. [Examples](../../../Silmaril/Logic/Lem/Sugar/Examples/Defs.lean)
use the file linker's actual child checker and define the list monad by Core terms.

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Lem.Sugar +Silmaril.Logic.Lem.Sugar.Tests +Silmaril.Logic.Lem.Sugar.Examples.Thms"
```

## Entry points

* `Sugar.Source.handles` identifies the supported forms. `Source.synth`
  accepts an optional type hint. `Source.check` enforces the result type.
  Both return a resolved expression and a derivation of `Source.From`.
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
Equality in singleton sets follows by quantifying over Boolean predicates.
On Booleans both operations have executable truth tables. List iteration
requires no classical quantifier. The [unbounded example][proof] proves
successful parsing and lowering and membership of every natural number.

The source caller supplies name resolution, type and class information and
the judgment for child expressions. A set is represented by `a → bool`.
That representation alone cannot distinguish a source set from a function.
The caller must enforce Lem's source types and set-class obligations before
erasure. More complex unrestricted names need inferred type hints. A
monad must supply unary `t` and the full schemes of `return` and `bind`.
Both orders of the bind type parameters are checked. An undetermined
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
