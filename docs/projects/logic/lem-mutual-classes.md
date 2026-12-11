# Ordered class constraints in mutual Lem definitions

Use [`Mutual.Qualified.Install`][install] for a signed group with a
proof of a unique solution. A recursive name has a single **monotype**
throughout the group. Its public scheme can put type parameters and
dictionaries in different orders. The two permutations are independent.

```lem
class (Test 'a)
  val probe : 'a -> bool
end
val left : forall 'a 'b. Test 'a, Test 'b => bool -> 'a -> 'b -> bool
val right : forall 'b 'a. Test 'b, Test 'a => bool -> 'a -> 'b -> bool
let rec left stop x y = if stop then probe x else right true x y
and right stop x y = if stop then probe y else left true x y
```

In the local scope both functions take `bool`, `'a`, `'b`, in that
order. To call the public `right` from `left`, specialize at `'b`,
`'a` and send the dictionary for `'b` first. The value arguments
stay in place. Two dictionaries can have the same carrier and disagree
on every input.

## Checking and publishing a group

The names below are in
`Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified`.
The [typed file][file] composes the class and group policies, runs the
common layout and class checker on the preceding jobs, and uses
`Shallow.Checkpoint.joinCode` to finish the exact schedule.

1. Choose the common parameter names `ps`, member names `xs`,
   plain `Signature ps.length xs.length` and nonempty `Prefix`.
   [`orders?`][source] reads each reserved scheme and tries
   [`CrossTarget.Order.check`][order] using the written names.
   Alternatively supply `Orders` with a proved alignment per member.
2. `read?` checks both the pending lowered types and the class
   reservations. It requires distinct parameter names, fresh canonical
   slots, no active method or replacement at those keys, and valid
   constraint prefixes. It checks every original RHS in the preceding
   class view with all recursive locals available. Success returns an
   `Origin` with a proof of equality to the input bindings.
3. Supply a [`Mutual.Implementation`][batch] of `o.bodies`. Its
   runtime and generic tables must each be the unique solution at
   every type assignment. `Origin.install` takes the class component,
   inclusion of the group rules, the original selected declaration and
   this implementation. `Slots.batch` publishes all members at their
   own schemes. `Origin.lookup`, `recorded` and `exposes` identify
   the symbols, all new notes and the qualified lookup after installation.

## What the proofs establish

| Result | Meaning and hypotheses |
| --- | --- |
| [`Origin.lowers`, `written_typed`][source] | The complete RHS lowers in the lexical class view. The actual written body is a typed subtree under the original wrappers. No value is read from the view's checking model. |
| [`Orders.forward`][thms], [`Orders.call_iff`][meaning] | Each local function equals the specialized public call. With distinct requirements, class selection at the rigid parameter goals reads exactly the given slots. This works in any containing fragment and instance table. |
| [`Alignment.wrapper_family`][thms] | The existing qualified Core wrapper computes an [equivalence on entire interpretations][families]. Both `toShared` and `toPublic` have proved inverse laws. |
| [`Origin.denotes_iff`, `equations_iff`][meaning] | For arbitrary candidate tables and dictionaries, the lexical [`Classes.Denotes`][denotes] judgment agrees with one unfolding. This follows from the inserted evidence and capture-avoiding substitution. It requires the preceding model to interpret the data primitives as `Data.model`. |
| [`Origin.targets_source_iff`][meaning] | Under the same data law, the simultaneous [target equations][targets] hold exactly when the lexical equations hold at every assignment. The restored terms refer to the **public** symbols. The HOL4 model conclusion uses a separated type library and injective symbol names. |
| [`Origin.unique_expansion`][meaning] | An admitted predecessor with the data law and solutions at all assignments has exactly one extension satisfying the lexical primitive relation. Other predecessor models require their own solutions. |

`Origin.installed` and `installed_generic` give the target equations
for the two designated interpretations. All statements about targets
refer to the mathematical internal HOL, Isabelle/HOL and HOL4 models.
Concrete factory choices in the body use the preceding table.
[Backend re-lookup][relookup] of a concrete goal can require additional
coherence evidence.

## Regression and scope

The [example proof][example] derives the functional on every candidate.
Two unfoldings yield the same answer regardless of the starting table.
The [tests][tests] replay both selectors, import the group with Boolean
and list instances, prove three assertions true and two false, and
distinguish two Boolean dictionaries. A second header reverses only
the type parameters and checks a written `'b` annotation. Omitting
`Test 'a` from `right` fails alignment. Calling `right true y x`
passes alignment and fails the body check.

```sh
T=Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Routes.Tests
lake build --wfail "+$T"
lake env leanchecker "$T"
```

At the [Lem pin][pin], `check_funs` creates one local type per name.
[`apply_specs_for_def`][specs] checks the group constraints against
each signature. [Existing declarations retain their schemes][exports].
[Substitution][subst] restores the recursive references and
[conditional dictionary insertion][printer] follows the callee's
constraint list. Running `lem -hol routes.lem use.lem` and
`lem -isa routes.lem use.lem` accepts the two files from the tests.
Both selectors also accept the annotated variant and reject the two
negative variants. These checks establish compiler acceptance and
emission only. Native termination obligations remain separate.

This opt-in installer covers one complete RHS per signed member, a
common set of named type parameters and a common nonempty set of
non-inline constraints. It checks clear tuple shapes at the group
interface and the class adapter's unambiguous uses in each body.
Unsigned inference, unequal constraint sets, size parameters, multiple
pattern clauses and changing recursive type instances are outside this
path. It leaves the [automatic list rule][lists] and Standard defaults
unchanged. A declined or exhausted read supplies no refutation.
Unique total equations alone do not prove operational termination.

[install]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Install.lean
[source]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Source.lean
[file]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Routes/File.lean
[example]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Routes/Thms.lean
[tests]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Routes/Tests.lean
[order]: ../../../Silmaril/Logic/Lem/CrossTarget/Order/Defs.lean
[thms]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Thms.lean
[families]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Order.lean
[meaning]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Meaning.lean
[denotes]: ../../../Silmaril/Logic/Lem/Classes/Interpretation/Defs.lean
[targets]: ../../../Silmaril/Logic/Lem/Recursion/Targets/Closed.lean
[batch]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Batch.lean
[relookup]: ../../../Silmaril/Logic/Lem/CrossTarget/Coherence/Check.lean
[lists]: lem-recursion.md#uniform-polymorphic-list-groups
[pin]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1830-L1856
[specs]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1734-L1791
[exports]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1970-L2016
[subst]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2439-L2446
[printer]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L877-L929
