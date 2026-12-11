# When a later Lem instance preserves a declaration

A later file can change the meaning of an earlier class method call even when
the client never imports that file. Equality of method types gives no
protection against this. Conversely, two different dictionaries can give
exactly the same value for the method a client uses.

[CrossTarget.Coherence.Thms][api] exports two ways to justify preservation.
One reasons about each specialized reference in a typed source expression.
The other checks the entire retranslation of a scheduled declaration. Both
allow different factories, including factories with different prerequisite
orders. Neither changes instance selection.

## What the backend looks up

The following rules apply at Lem revision `3802cb04b53d5f1096a464e51ecbfb2a750a7ccd`.

* [Registration][register] prepends an instance to its class. An
  [overlap warning][overlap] can leave both instances available.
* [Matching][match] normalizes the wanted head, compares tuple arity or
  constructor path, and tries candidates in order. A concrete unsatisfied
  prerequisite can rule a candidate out. Parameter prerequisites remain
  abstract. Default instances cannot discharge a bare parameter.
* [The driver][driver] passes the final environment to the backends.
  [Method rewriting][method] looks up the specialized method again.
  [Dictionary insertion][insert] also looks up suppliers for a qualified
  constant.

The existing [scheduled API][scheduled] exposes each cut in the typed file
chain. Use `Scheduled.origin? d key` with a canonical key, then `a.check`
and `o.update`. `a.job` and [`Build.install_site`][site] locate the
installation in its source file and lexical block, including the remaining
suffix. `a.site.through` transports preceding symbols. `Site.latest_eq`
keeps the original inventory except for the ordered factory table.
Only later factory keys are exposed through the updated world. Name
resolution, local dictionary slots and the source signature stay at the
original scope. `Site.resolve_iff` and `shadowed_iff` still characterize
**identity** of selected trees. Equal interpretation can hold after that
test fails.

## The semantic criterion

At a fixed model, type assignment and partial assignment of parameter
dictionaries, [`Supplies`][defs] requires a tree selected by
[`Classes.Selected`][resolution] and successful interpretation of its
leaves and factories. `supplies_iff` reduces the question to any proved
selection, including one returned by `Classes.resolve_selected`.

[`Preserves`][uses] requires that each previous supply of a reference's
arguments can be replaced by a successful supply that gives the same
specialized symbol value.

* `preserves_iff` uses the uniqueness of both supplied vectors.
  `method_iff` reduces the condition to equality of the projected field.
  Qualified consumers can observe more of their arguments. Equal supplied
  dictionaries suffice for any such consumer (`of_supplies`).
* `contexts_iff` gives necessity and sufficiency for preservation of
  **all** successfully interpreted clients whose references lie in a given
  list. Necessity follows by taking a single global as the client.
  Sufficiency includes lambdas and higher-order applications. A particular
  client may mask a difference it never observes.
* `of_retains` recovers the previous unchanged-tree case.
  `OnUses.denotes` and `transport` give the unique new denotation from
  a previous success. `reselect` applies this at a direct class
  installation. It recovers the admitted original typed body, the actual
  earlier instance table and the registered value. For each assignment
  satisfying the local criterion, that very body, renamed into the final
  signature and interpreted with the final table, denotes exactly the
  installed value.

## Obtaining evidence

| Operation | Evidence on success |
| --- | --- |
| [`atSite? a ref`][ref] | Loads both actual tables. Uses ordered insertion under the caller's dictionary telescope. `AtSite.common` gives a value for both interpretations for every assignment. `onUses` assembles these proofs at the references of the transported body. |
| [`atKey? a ref keys`][api] | Uses [`buildKey`][keys] with the same source specialization keys on both sides. [`KeyedAgreement`][keyed] gives both unique semantic argument vectors using `Adapter.ValueAt` and equality of the consumed value. |
| [`check? o r`][check] | Checks a successful `r : o.Updated` against the transported body. `Stable.meaning` and `o.denotes` give the two scoped source judgments for one installed interpretation, including the mixed path. |
| [`separates? a ref δ ds obs`][ref] | For executable models, a distinguishing Boolean observation **after both searches succeed** refutes `AtSite`. `unstable` similarly accepts a distinguishing application of the whole declaration. |

The positive checks use [certified expansion][compound] followed by
[product projection and beta reduction][projection]. A projection step
checks the entire typed product and selector against the world's intrinsic
data operations. This can discard unrelated fields, even inside a
prerequisite dictionary. No primitive runs during this comparison. The
remaining terms must agree by the existing typed syntax check. The
optional `keep` list suppresses expansion at named definitions.

The two reference checks establish facts about the **supplied** reference.
For reuse, match it to an occurrence in the admitted source body. For
indexed calls supply the arguments of the original checked specialization.
A carrier equality alone cannot recover the grouping of a tuple. The
unindexed criterion uses `Classes.Denotes`. It does not identify this
search with indexed search on ambiguous carriers. The whole-declaration
check uses the two actual readings. For a change in the public telescope
itself, see [CrossTarget.Order][order].

## Regressions and boundaries

The [kernel tests][tests] parse Base, Client and Right in that order and
link both target selections. Client imports only Base. Right registers
two new factories. The typed terms identify the old and new suppliers.

| Client | Effect of adding Right |
| --- | --- |
| `pass` | The `keep` field agrees as a function although `change` differs. |
| `swap` | The pair factory reverses its prerequisites from 0, 1 to 1, 0 and changes an unused field. Both bodies use the first **caller** dictionary. Agreement holds for every type and dictionary assignment. |
| `fail` | The installed result is false. The new result is true. Applying the same typed `change` reference to true also refutes agreement independently of re-elaborating the client. |

The first two declarations fail ordinary expanded-body comparison and
pass the projection check. A concrete indexed pair also changes both
prerequisite suppliers. Zero search depth gives neither a positive nor a
negative certificate. Exhaustion, missing locals, unsupported syntax and
insufficient unfolding cannot serve as evidence of disagreement.

The judgments use the linked runtime and the original interpretations of
other symbols, including factory bodies. They do not recursively
recompile dependencies, assume class laws or compare arbitrary target
implementations. Whole-program preservation would additionally need to
account for changes inside those dependencies. The declarations must be
recognized by the scheduled checker. The local semantic criterion applies
to the rank-one class fragment. The grouping, method declarations and
instance implementations come from the existing class interfaces.

The [differential check][runner] takes the exact source strings from Lean.
It builds the pinned compiler and runs `-hol -isa -no_dep_reorder` with
and without Right. It compares all three emitted definition bodies,
including binder order and the projected slot, up to whitespace. This
test does not prove the OCaml compiler or validate external theories in
the HOL4 or Isabelle kernels.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.CrossTarget.Coherence.Tests'
lake env leanchecker Silmaril.Logic.Lem.CrossTarget.Coherence.Tests
python3 -B tests/lem/backend_coherence.py
```

The Python command also accepts a local Lem Git repository. It needs the
OCaml build dependencies used by [the other joint backend tests][joint].

[api]: ../../../Silmaril/Logic/Lem/CrossTarget/Coherence/Thms.lean
[register]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1016-L1031
[overlap]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3354-L3364
[match]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L969-L1094
[driver]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L453-L476
[method]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L773-L810
[insert]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L887-L913
[scheduled]: ../../../Silmaril/Logic/Lem/CrossTarget/Scheduled/Thms.lean
[site]: ../../../Silmaril/Logic/Lem/Elaboration/Thms.lean
[defs]: ../../../Silmaril/Logic/Lem/CrossTarget/Coherence/Defs.lean
[resolution]: ../../../Silmaril/Logic/Lem/Classes/Resolution/Thms.lean
[uses]: ../../../Silmaril/Logic/Lem/CrossTarget/Coherence/Uses.lean
[ref]: ../../../Silmaril/Logic/Lem/CrossTarget/Coherence/Reference.lean
[keys]: ../../../Silmaril/Logic/Lem/Classes/Adapter/Keys.lean
[keyed]: ../../../Silmaril/Logic/Lem/CrossTarget/Coherence/Keyed.lean
[check]: ../../../Silmaril/Logic/Lem/CrossTarget/Coherence/Check.lean
[projection]: ../../../Silmaril/Logic/Lem/CrossTarget/Coherence/Projection.lean
[compound]: ../../../Silmaril/Logic/Lem/CrossTarget/Compound/Thms.lean
[order]: ../../../Silmaril/Logic/Lem/CrossTarget/Order/Thms.lean
[tests]: ../../../Silmaril/Logic/Lem/CrossTarget/Coherence/Tests.lean
[runner]: ../../../tests/lem/backend_coherence.py
[joint]: lem-cross-target.md
