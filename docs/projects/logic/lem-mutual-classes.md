# Ordered class constraints in mutual Lem definitions

For inferred prefixes, unequal type arities or unused constraints, see
[inferred constraints and unequal exports](#inferred-constraints-and-unequal-exports).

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

## Inferred constraints and unequal exports

Use [`Mutual.Qualified.Residual.Install`][ri] for groups where every
member exports a nonempty class prefix. The prefixes need not be
permutations of one another. The common **residual** consists of the
requirements that remain after instance selection across all the bodies.
It can be empty. Public parameter lists may differ in length and order.

```lem
class (Test 'a)
  val probe : 'a -> bool
end
val wide : forall 'b 'a. Test 'b, Test 'a => bool -> 'a -> 'b -> bool
val narrow : forall 'a. Test 'a => bool -> 'a -> bool
let rec wide b x y = if b then narrow false x else wide true x y
and narrow b x = if b then probe x else narrow true x
```

Only `Test 'a` is needed inside the group. `wide` still exports both
dictionaries. Its recursive call to `narrow` uses the second. Replacing
`then narrow false x` by `then probe y` makes `Test 'b` necessary.
The requirement applies even to `narrow`, which has no call to `wide`.
Its specification cannot cover that key.

### Forming and solving a group

Names below are in `Mutual.Qualified.Residual`.

1. At the preceding scope, [`rows?`][rs] takes a proposal for the common
   monotypes and the original bindings in order. It retains the
   `Mutual.Row` trees in the lexical class view. `Rows.written_typed`
   finds the written RHS under its original wrappers.
2. `Rows.infer?` computes the ordered union of the residuals, reads
   signed reservations and proposes parameter indices by spelling.
   Alternatively pass a [`Layout`][rd] to `Rows.check?`. Both check
   the pending lowered signatures, actual class reservations, nominal
   keys and parameter injections. An unsigned export uses the common
   parameters and exactly the inferred prefix. A signed export must
   cover the union at its own indices. Its dictionary order is preserved.
3. Supply a `Mutual.Implementation` for the common recursive functions.
   `Program.uniform` suffices for uniform parameters. Otherwise give
   `Program` the runtime and generic models at the written schemes
   with proofs that their instances realize the solved wrappers. The
   [probe][rp] proves this from the parsed bodies and four unfoldings.
4. Compose `Residual.rules` with the class component and call
   `Origin.install` on the selected source declaration.
   `Slots.batchAt` assigns only the public names. `Origin.exposes`
   recovers the qualified lookups after the class notes are recorded.
   Standard defaults and the signed permutation installer are unchanged.

### Why an extra argument can be ignored

[`Rows.minimal`][rm] characterizes independent `Classes.Translates`
derivations in **all** members for every proposed list of dictionary
keys. Collection visits both sides of each application, under binders,
and follows chosen factories through their prerequisites. A reference
to an earlier global needs its entire qualified interface. Recursive
locals have plain types. `Origin.absent` identifies keys absent from
every row. `Rows.admissible_iff` characterizes group formation without
an evaluator or a search bound. At unambiguous rigid monotypes,
`Rows.inference_iff` also ranges over fresh inferences of hidden
arguments. `Probe.no_elaboration` uses this result for the negative input.

The [source relation][rs] requires a simultaneous solution of the
original `Classes.Denotes` equations at every caller's **full**
dictionary assignment. The returned function must equal that member
of the solution. This definition imposes no projection or parametricity
law. Under standard data primitives and pointwise unique worker
solutions, `Origin.lexical_iff` proves uniqueness at each tuple by
replacing the solution there. `independent` and `calls` then prove
invariance under changes to extra dictionaries and agreement with
public calls sharing the live dictionaries.

`Origin.exists_iff` uses [`Family.realizes_iff`][rf] to characterize
existence of a single public model. The wrapped tables must agree
when a member's public type parameters are held fixed. Under that
condition, `unique_expansion` gives exactly one extension of an admitted
predecessor with standard data and unique solutions. `realized_iff`
identifies the lexical relation with simultaneous internal HOL,
Isabelle/HOL and HOL4 equations for the private functions and their
public wrappers. The HOL4 realization uses separated type carriers
and injective symbol names. No external printer is trusted in these proofs.

### Pin comparison

The pin [solves constraints][solve] and checks [inclusion][subset]
in **each** existing specification. New names get the group's constraints.
For instance methods, [temporary instances for declared prerequisites][inst]
are available alongside earlier factories. The checker [rejects residual
goals][meth] and [recursive methods][irec]. The existing
[`Backend.factory_iff`][pass], [`FieldOf`][field] and
[`ImplementsInstance.denotes`][instance] already cover these method
obligations. No additional method-generalization rule is needed.

| Original input | Result |
| --- | --- |
| [Unsigned pair][re] | Only `first` uses `C` directly. Both exports get `C`. The kernel checks the whole file and an importing client on both selectors. |
| [Same pair with prefixes `[C,D]` and `[C,E]`][re] | All three printers emit both cross-calls. The caller lacks the callee's extra dictionary. Isabelle reports an RHS-only variable, HOL4 reports schematic variables and fails to define the group, and OCaml reports an unbound value. [`Example.direct`][rex] rules out direct rigid forwarding in either direction for any instance table. The private functions yield a sound **derived** interpretation. External clients must still supply the exported extras. |
| [Unequal probe][rp] | All three printers emit the call with `Test 'a`. `Probe.public_equations` proves the corresponding equations at the installed names. Native companion proofs establish the two results after discharging termination. Isabelle adds a type witness to `narrow`. The result is independent of this witness. |
| [Changed probe][rpd] | All three printers reject the missing `Test 'b`. Lean proves that the checked rows admit no such group at any residual prefix. |
| [Singleton, empty residual, earlier qualified helper][rt] | Formation tests include unsigned self recursion and an unused requirement of an external helper which remains mandatory at the call. |

The [printer][printer] may introduce a free variable when a specialized
constraint has no matching instance. The derived translation calls the
private member directly. It never supplies a made-up dictionary.
Some mixed signed/unsigned inputs type-check in the pin but reach an
[assertion during substitution][mixed]. Acceptance by the derived
rule does not guarantee that the pin emits a usable file.

### Reproduction and limits

```sh
T=Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Qualified.Residual.Tests
lake build --wfail "+$T"
lake env leanchecker "$T"
python3 tests/lem/mutual_classes.py "$LEM"
python3 tests/lem/mutual_classes.py "$LEM" --native
```

The [comparison][rc] uses a built checkout of the [Lem pin][pin].
Native replay uses [HOL4][holpin] in `HOLDIR`, Isabelle2026
(`096842708b28`) and `ocamlc` on `PATH`. The unmodified probe's HOL4
script fails at `Lib.with_flag`. In a separate copy the test changes
only that command to `HOLFlags.with_bflags`. The companion checks
for no remaining hypotheses and permits only an empty tag or
`DISK_THM`. The Isabelle companion imports the unchanged theory and
checks for no oracles. The OCaml test makes the unused method raise.

This rule infers class constraints at supplied, checked monotypes.
It does not prove principal inference of the group's plain types or
solve arbitrary recursion. It uses one complete RHS per name, clear
tuple shapes, rigid type parameters, and the preceding instance table.
Mixed plain and qualified exports, size parameters, multiple pattern
rows, backend re-selection and a general proof of operational
termination are outside this rule. Bounded search failure is inconclusive.

[ri]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Residual/Install.lean
[rs]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Residual/Source.lean
[rd]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Residual/Defs.lean
[rm]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Residual/Meaning.lean
[rf]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Family/Thms.lean
[re]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Residual/Example.lean
[rex]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Residual/File.lean
[rp]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Residual/Probe/Thms.lean
[rpd]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Residual/Probe/Defs.lean
[rt]: ../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Qualified/Residual/Tests.lean
[rc]: ../../../tests/lem/mutual_classes.py
[solve]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1840-L1901
[subset]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L612-L623
[inst]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3370-L3407
[meth]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1797-L1817
[irec]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2547-L2568
[pass]: ../../../Silmaril/Logic/Lem/Classes/Passing/Thms.lean
[field]: ../../../Silmaril/Logic/Lem/Classes/Adapter/Body.lean
[instance]: ../../../Silmaril/Logic/Lem/Classes/Interpretation/Thms.lean
[mixed]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/trans.ml#L730-L734
[holpin]: https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f
