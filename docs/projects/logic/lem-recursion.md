# Recursive Lem functions

Import [`Silmaril.Logic.Lem.Recursion`][api]. A group gives simultaneous
equations for fresh [Core](lem-core.md) functions. The library constructs
their least partial denotation, checks sufficient termination conditions,
and lowers each clause to a typed equality in sorted internal HOL.

## Linking a group from source

Use [`Standard.linkSources`](lem-standard.md) for checked imports,
datatype patterns and overloaded operations. For every active recursive
group in the actual parse, [`Source.standard_targets`][standardtargets]
recovers the lexical path, the active expression policy, the reduct of
the final runtime and witnesses for all three target interpretations.

The [recursion adapter][source] also works with the ordinary
[file linker](lem-elaboration.md) as shown below. Combine
`Recursion.Source.adapter t D` with other components to share expression
checking. The smaller `hooksIn t r i D` requires only
`i : (policy t).Included r`. It handles unary groups, termination
requests and the cons import. Curried singletons need the full adapter's
inclusion of declaration rules with premises.

```lean
import Silmaril.Logic.Lem.Recursion.Source
open Silmaril.Logic.Lem
open Recursion.Source

def sources : Elaboration.Sources := [("all.lem", "val all_true : list bool -> bool
let rec all_true [] = true
    and all_true (h :: t) = if h then all_true t else false
assert p : all_true [true; false]")]

#eval (Elaboration.linkSourcesWith (policy .hol) Core.TypeModel.unit
  (hooks .hol _) sources).toOption.map fun d => d.development.claims.map (·.run)
-- some [false]
```

The [kernel-checked example][sourceexample] proves successful parsing
and linking and the value of this assertion. Termination justifies the
equations. The assertion itself can still be false.

### Passing the recursive function as an argument

Here is a [§6.2.4][manual] binding outside the automatic saturated-call
rules. The first argument to `apply` is the entire function.

```lem
let apply f x = f x
let rec flip b = if b then false else apply flip true
```

The [two parsed files](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Flip/Defs.lean)
differ only in the last word. [`Flip.of_equations`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Flip/Thms.lean)
uses the preceding polymorphic definition of `apply` to identify the
functional on **every** proposed recursive function `f`.

| Last argument | Value of the body at `true` | Value at `false` | Consequence |
| --- | --- | --- | --- |
| `true` | `false` | `f true` | Rank `true` at 0 and `false` at 1. The unique solution is constant `false`. |
| `b` | `false` | `f false` | Constant `false` and Boolean negation both solve the equation. `Flip.no_program` rules out every descent certificate for this reading. |

The type of `apply` alone is insufficient. `Flip.needs_apply` replaces
its interpretation by one that calls `f` at the argument carrier's
designated point. On Booleans this is `false`, so even the first file
loses well-founded dependence.

To certify another binding, use the modules under
`Silmaril.Logic.Lem.Recursion.HigherOrder`.

1. [`read?`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Source.lean)
   takes a `Spine.Specification` at an arrow type and the preceding
   expression checker. It binds self locally at that rigid type and reads
   the ordinary source tree emitting the exact checked term.
   `Origin.step_eq` identifies Core evaluation with direct tree
   interpretation when the model realizes the data and list primitives.
2. Prove [`Local Φ r`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Defs.lean).
   At input `x`, agreement of any two functions on all `y` with
   `r y x` must imply agreement of their body values at `x`.
   `Origin.descent` takes this proof for the source functional and a
   decidable well-founded order. The evaluator recurses only on
   predecessors and supplies a default elsewhere.
   [`Local.equation` and `Local.unique`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Thms.lean)
   prove unfolding and independence of that default. For existing
   decreasing groups, `run_group` recovers `Group.evalWF`.
3. `Origin.targets_source_iff` characterizes `ClosedTargets` for the
   restored global even without descent. `Descent.determines` supplies
   the uniqueness premise for the [independent target model criteria](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/Thms.lean).
   `unique_expansion` gives one expansion of an admitted old model when
   descent holds at **every** type assignment in that model.

The [opt-in installation](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Install.lean)
handles a selected monomorphic singleton. Supply proofs for the runtime
and generic interpretations of its imports. In the
[complete development](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Flip/File.lean),
`Flip.equation_iff` characterizes the exported `flip` using the
exported `apply`. [`Flip.reconstructed`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Flip/Whole.lean)
matches both original operands to the code for HOL4 and Isabelle.
The [client](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Flip/Tests.lean)
imports that development with `Elaboration.linkAfter`.

```sh
T=Silmaril.Logic.Lem.Recursion.HigherOrder.Flip
lake build --wfail "+$T.Tests"
lake env leanchecker --fresh "$T.Whole"
```

The [pinned backends](#what-the-lem-backends-request) emit deferred
definitions for both files. `Standard.linkSources` declines both.
The proofs establish a total Lean evaluator and extensional equations.
They do not prove termination of an arbitrary strict evaluation of the
original body, discharge external prover obligations or infer ranks.

### Mutual higher-order recursion at shared type parameters

[`HigherOrder.Mutual`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Source.lean)
binds **all** recursive functions locally, in declaration order.
Each has its own domain and codomain in the existing `Signature n k`.
One ordinary RHS per name is checked against the preceding imports.
Recursive uses keep the same type assignment, even when a member is
passed to an earlier polymorphic function.

```lem
let apply f x = f x
val first : forall 'a. bool -> 'a -> 'a -> 'a
val second : forall 'a. bool -> 'a -> 'a -> 'a
let rec first b = if b then (fun x _y -> x) else apply second b
and second b = if b then (fun _x y -> y) else apply first true
```

[`Pick.of_equations`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Pick/Thms.lean)
uses the checked `apply` equation to recover a saturated group on
every candidate table. Rank `first false` at 2, `second false` at 1
and both true inputs at 0. Only `second true` chooses the second
argument. [`Pick.equation_iff` and `Pick.reconstructed`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Pick/File.lean)
give uniqueness of the exported table at each assignment and match
all three written operands to the typed development.

Changing the last word to `b` creates a cycle. `Pick.domain` proves
that the saturated group's least graph contains results exactly at
`true`. Both projections solve the cyclic part of the total equations.
`Pick.cyclic_iff` proves that extensional descent holds precisely on
singleton parameter carriers. The Boolean instance therefore rules
out installation of the polymorphic group. Pinned Lem emits deferred
definitions for both files.

The [comparison theorems](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Thms.lean)
use agreement on arbitrary total tables. `saturated` derives it from
`Demand` for plain clauses with standard data operations.
`completes` preserves the least graph, `solution_eq` requires totality,
and `solutions_group` identifies the equation contracts given agreement
at every assignment. `Origin.targets_source_iff` requires standard data
and list operations. The [opt-in installation](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Install.lean)
requires descent at every assignment for both runtime and generic
imports. The [whole-source contract](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Written.lean)
retains each focused subtree by position. There is no polymorphic
recursion across assignments, automatic search or new pattern rule.

```sh
T=Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Pick.Tests
lake build --wfail "+$T"
lake env leanchecker --fresh "$T"
```

Groups with signed class constraints can use the
[ordered dictionary installer](lem-mutual-classes.md). It keeps recursive
monotypes fixed and checks each member's public parameter and constraint
order separately.

### Installing a unique solution

Use [`Mutual.Supplied`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Supplied.lean)
when the ordinary typed bodies have a unique solution but dependence on
the first argument alone cannot justify the old `Program`. For each
type assignment and predecessor interpretation, a
[`Solution u M δ`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Solution.lean)
supplies a table `eval` and proves that a candidate is fixed by the
typed functional exactly when it equals `eval`.

| Evidence | Constructor |
| --- | --- |
| An existing descent certificate | `Descent.solution`. `Program.implementation` preserves the original tables. |
| Dependence on a well-founded order over more arguments | [`Arguments.solution`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Arguments.lean) uncurries a chosen number of arrows per member, runs `HigherOrder.run` and curries the result. `Solution.ofLocal` allows any equivalent table coordinates. Executable orders need a decision procedure. |
| Agreement on every candidate with a demand group | `Solution.ofTotal` takes `Group.Total` and an implementation agreeing on the least graph. `Solution.ofBound` runs `Group.eval` at a depth proved sufficient for each input. |

`Solution.graph_iff` recovers the least graph of an agreeing group by
restricting the unique table to **that group's domain**. Agreement of
total functionals alone does not identify demand. In the cyclic selector
example, `Pick.cyclic_solution_iff` permits a unique table on singleton
carriers. `Pick.domain` still excludes both false inputs.
`Pick.no_implementation` rules out a solution at all type assignments.

The [two original files](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Relay/Defs.lean)
each start with `let relay f y = f y`.

```lem
val carry : forall 'a. 'a -> bool -> 'a
let rec carry x b = if b then x else relay (carry x) true
```

At fixed `x`, rank `true` below `false`. The result is always `x`.
On a carrier with two distinct values, no order on `x` alone works.

```lem
val guardbit : bool -> bool
let rec guardbit b =
  if b then false else if relay guardbit true then relay guardbit b else false
```

An arbitrary candidate can answer `true` at `true` and trigger a
self-call at `false`. No well-founded order satisfies locality.
The demand evaluator returns `false` on either input at depth two.
[`Relay.of_equations` and `no_program`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Relay/Thms.lean)
use the preceding equation and prove the old rule cannot handle either
reading. [`carry_value`, `guardbit_graph` and `reconstructed`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Relay/File.lean)
identify the named exports and recover both original operands. Pinned
Lem emits deferred definitions. Standard declines both files.

For another source policy, import
[`Mutual.Batch`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Batch.lean).
`Implementation w u` needs runtime and generic solutions at every
assignment. `Slots.primitives` works on arbitrary typed bodies.
`Slots.batch` accepts models at the exported schemes. In that case
the client must justify any change of parameter order and the equations.
Both paths require distinct fresh keys and separate authorization to
publish. For ordinary bodies, `Supplied.atDeclaration` supplies the
matching whole-source trees. `Solution.unique_expansion` needs solutions
at the actual admitted imports. No result here certifies execution of
emitted code.

```sh
T=Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Relay.Tests
lake build --wfail "+$T"
lake env leanchecker --fresh "$T"
```

### Different public type parameters in one recursive group

The [pinned checker](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1830-L1854)
gives each recursive name one local monotype before applying the
specifications. Members can export different schemes. With
`let relay f b = f b` in `lib.lem`, consider this [original group](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Family/Swap/Defs.lean).

```lem
import Lib
val ping : forall 'a 'b. bool -> 'a -> 'b -> 'a
val pong : forall 'b 'a. bool -> 'b -> 'a -> 'a
val checkbit : bool -> bool
let rec ping b x y = if b then x else Lib.relay pong (checkbit b) y x
and pong b y x = if b then x else Lib.relay ping true x y
and checkbit b = if b then false else checkbit true
```

At local assignment `(A,B)`, the public assignments are `(A,B)`,
`(B,A)` and `()`. [`Mutual.Exports`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Family/Defs.lean)
checks an injective, name-preserving index map and the instantiated
arrow of each member. Pass it as the optional last argument of
`Mutual.Origin`. The same `Row`, `written` and `Written.trees` give
typing and the original operands before any existence proof.

* [`Family.targets_source_iff`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Family/Thms.lean)
  identifies the source equations with `ClosedTargets` under standard
  data and lists. `solutions` uses **one** public model at every
  assignment. `uniform` recovers the earlier relation. For an agreeing
  demand group, `completes` preserves its least graph and
  `guarded_source` gives the source equation on its domain.
* `realizes_iff` and `table_injective` characterize the image and
  uniqueness of a public model for given local tables. An entire
  member function must stay unchanged whenever its own assignment
  stays unchanged. In particular, there is only one `checkbit`.
  Given unique local solutions, `exists_iff` reduces existence to
  this condition. `ofInstances` accepts an executable model and
  proof that it realizes those solutions.
* The [opt-in rule](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Family/Install.lean)
  requires unique total interpretations for the runtime and generic
  imports. [`Swap.reconstructed`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Family/Swap/File.lean)
  matches both linked files. `Swap.no_shared` rules out the default
  parameter list for these signatures. Standard declines the group.

[`Swap.of_equations` and `bounded`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Family/Swap/Thms.lean)
use the imported equation and prove success of the displayed group's
demand evaluator at depth three. Replacing the final `true` by `b`
leaves two distinct public equation models. `domain` excludes
`checkbit false` and `ping false`, and `no_implementation` excludes
unique publication for that reading. Lem emits both variants with
deferred prover obligations. Equation agreement alone never identifies
a strict evaluation strategy.

This rule covers ordinary type parameters. A cycle calling back on
`list 'a` in place of `'a` can fail the pin's occurs check. Mixed
symbolic lengths use [separate profile and source evidence](#symbolic-lengths-and-classes-in-a-recursive-group). Even when
Isabelle emission succeeds, the pin can [decline numeric recursion](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/def_trans.ml#L553-L561)
for HOL4 and OCaml. Neither case follows from permuting public parameters.

```sh
T=Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Swap.Tests
lake build --wfail "+$T"
lake env leanchecker --fresh "$T"
```

#### Qualified permutations and the common family interface

[`Family.Instances G S`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Family/Defs.lean)
takes one closed typed term per local arrow. The public fragment `G`
can contain schemes of different arities. Given unique solutions
`all` at the local assignments, [`tables_iff`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Family/Thms.lean)
characterizes the public models realizing them. Use
`Family.ofTables a all v inj agree` when the wrappers distinguish
public models and `v` realizes those tables. The converse
`Family.Solution.toInstance` uses surjectivity onto **entire families**
of local tables. `Swap.inconsistent_choices` shows the limitation.
Choosing different looping solutions at `Unit` and `Bool` can make
the monomorphic `checkbit false` disagree with itself.

For [signed class groups](lem-mutual-classes.md), import
[`Mutual.Family.Qualified`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Family/Qualified.lean).
`Qualified.Orders.instances` uses the checked wrappers for both
permutations. `tableEquiv` proves bijectivity. `familySolution`
and `pointwise` convert the supplied proofs in either direction,
preserving the installed model. `family_targets_iff` identifies
the two target conditions. Under standard data,
`Qualified.Origin.family_iff` identifies the lexical source relation
for arbitrary candidates. A caller with different requirements must
still justify dictionary selection at the original goals and prove
that the resulting tables come from one public model.
The [regression](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Family/Tests.lean)
uses the original Routes installation and the Swap projection.

### Symbolic lengths and classes in a recursive group

Import [`Mutual.Sized.Written`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Written.lean)
for an opt-in, proof-supplied rule. In the [two source files](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Tick/Defs.lean)
the signatures quantify `'a` and `''n >= 1`. The left member takes
`Has 'a, C ''n` and the right takes `C ''n, Has 'a`. The first body
uses the other function as a value.

```lem
let rec tickleft b x xs = if b then keep x else let next = tickright in next true x xs
and tickright b x xs = if b then test xs else tickleft true x xs
```

* [`readRow` and `Origin`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Source.lean)
  use the original bindings, frozen specifications and
  [mixed numeric judgments](lem-numeric.md#mixed-type-and-length-predicates).
  Each name has one local arrow. The type and length parameter lists,
  ranges and set of predicates are common. Each signature includes a
  length predicate. A route matches the class key, parameter kind,
  index and symbolic dictionary type. `pick_self` and `pick_comp`
  prove that crossings preserve the selected slot. The rule allows
  different arrows and dictionary orders, including higher-order results.
* [`Origin.reading` and `targets_source_iff`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Meaning.lean)
  recover the exact operand below each header. The trees are fixed
  before choosing any solutions. At the prepared vector carriers,
  assume standard data and vectors and the numeric payload laws for
  the incoming model. Then both induced families of closed equations
  hold iff the source equations hold for every admitted width tuple,
  type assignment and dictionary value. The simultaneous ground HOL4
  realization in `ClosedTargets` requires a separated library and
  injective naming.
* [`Header.tables`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Thms.lean)
  gives a bijection from public models to families of local tables.
  Every member exports all rigid parameters, so no projection loses
  an assignment. The symbols distinguish widths even at equal erased
  types. [`Program`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Install.lean)
  requires unique total solutions at every assignment for the runtime
  and generic interpretations. `Origin.source_iff` characterizes the
  runtime table. `Written.issued` gives the matching whole-source
  installation. `linked` and `linked_targets` preserve the table,
  canonical keys and equations through subsequent extensions.

Two unfoldings of the [checked functional](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Tick/Thms.lean)
determine both functions. An [importing client](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Tick/Tests.lean)
uses a module alias and the ASCII spelling of `tickleft`.
[`Tick.canonical` and `result_at`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Tick/File.lean)
identify its key and give its value at arbitrary dictionaries and
inputs. Inside the group the pin requires the primary name.
Replacing both recursive `true` arguments with `b` preserves typing.
`loop_source`, `different_models` and `no_program` exhibit two
solutions disagreeing at `false` and exclude unique publication.
The pinned compiler emits both groups with
`-isa -wl err -auxiliary_level none`. Its HOL4 and OCaml backends
[decline numeric recursion](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/def_trans.ml#L553-L561).
Emission establishes neither prover acceptance nor termination.
Standard does not infer these proofs. Groups that project out
lengths or have different ranges or predicate sets need further evidence.

```sh
T=Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick.Tests
lake build --wfail "+$T"
lake env leanchecker --fresh "$T"
```

#### Ordered clauses with symbolic lengths or class predicates

The [four-clause file](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Ordered/Probe/Defs.lean)
uses the same two signatures. The order matters even at `true`, where
both clauses of each member match.

```lem
let rec tickleft true x _ : bool = keep x
and tickright true _ xs = test (xs : vector bool ''n)
and tickleft _ x xs = tickright true x xs
and tickright _ x xs = tickleft true x xs
```

Use `Sized.Ordered` under the same `Sized.rules` policy. It shares
the occurrence order and [decision code](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Clauses/Body.lean)
with [ordinary curried groups](lem-supplied-clauses.md).

1. Reserve each original `val`, including any ASCII alias. For a type-only
   predicate list or no predicates, `Ordered.reserve` opts into family
   publication at that job. Use `Header.bare` for an empty prefix.
   [`checkSigned` and `readRHS`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Ordered/Read.lean)
   check the frozen scheme and symbolic body. A sample guides inference.
2. Supply a [matrix](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Ordered/Defs.lean).
   Split the symbolic arrow at each member's written arity. At **every**
   admitted width tuple the pattern locals in scope must equal the
   specialized binders followed by peers and hidden inputs. Supply
   exhaustiveness or explicit inclusion of `Pattern.Partial.Parameter.rules`
   for the chosen profile. Only the latter permits the carrier's point
   on a miss. `Ordered.issued` recovers all original operand trees in
   file order, even for shadowed rows. `Matrix.original_code` recovers
   the exact specialized RHS. `Header.allocation` bijects width/member
   pairs with fresh symbols, even when the erased schemes coincide.
3. [`unfolds_iff`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Ordered/Thms.lean)
   identifies one compiled step on arbitrary peers with the first matching
   source RHS, under the matrix's pattern, data and list laws and
   faithful runtime vectors. `portable` characterizes the induced target
   equations when the old reduct is the lexical runtime. Publication
   requires the same runtime and generic uniqueness proofs as above.
   [`single_iff`, `Program.transfer` and `ofStructural`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Ordered/Transfer.lean)
   let you reuse an equivalent open functional or a separately checked
   demand group. The parameter, range and predicate sharing requirements
   still apply. Standard inference is unchanged.

[`Probe.results` and `priority`](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Ordered/Probe/File.lean)
give the exported answers for arbitrary types, widths and dictionaries
and distinguish the first row from the wildcard. The
[importing client](../../../Silmaril/Logic/Lem/Recursion/HigherOrder/Mutual/Sized/Ordered/Tests.lean)
observes `[false, true, true, false]` at width two. Changing the annotation
to `vector bool 1` fails even though the sample has width one.
The [pinned replay](../../../tests/lem/recursion/ordered.py) checks
Isabelle signatures, row order, dictionary arguments and rejection of the control.
For the type-only and size-only groups in `smaller.lem`, the Lean test
checks reservations only. HOL4 and OCaml decline the
combined group. The replay runs no native prover and gives no termination
or printer correctness guarantee.

```sh
T=Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Ordered.Tests
lake build --wfail "+$T"
lake env leanchecker --fresh "$T"
PYTHONPATH=tests/lem python3 -B -m recursion.ordered
```

### Original bodies of simultaneous groups

Use [`Recursion.Source.Written.Whole`](../../../Silmaril/Logic/Lem/Recursion/Source/Written/Whole.lean)
for the `GroupDeclares` branch. `Written.covered_iff` characterizes
`Whole.Covered` for the actual extension, scope, declaration and
publication. `Written.aligned` constructs an installation in any
contract containing this branch. `Written.Aligned` pins the trees
and both frames. `mutual_job` recovers it from an authorized job
governed by this policy when several names are published.
The executable [`Written.standardReader`](../../../Silmaril/Logic/Lem/Recursion/Source/Written/Read.lean)
uses this inversion. It declines installations with fewer than two
public names. Fresh symbols are compared by member index so later
claims can use them without conflating functions of equal type. Run
`lake build --wfail +Silmaril.Logic.Lem.Recursion.Source.Written.ReadTests`
for complete Standard files on both selections.

The plan uses every original binding index, including repeated
occurrences. Each operand has one context with the group's shared
type parameters. Result annotations are checked separately so the
tree starts at the written expression.
`Inputs` justifies the simultaneous scope, including any private
signatures for [fresh list members](#fresh-mutual-list-names) or
natural patterns. The reference rule checks lexical resolution,
absence of local shadowing, and the exact imported symbol
or fresh slot with all type arguments. The list match rule checks its
scrutinee and original pattern order and retains both arms as children.
An outer match has a declaration rule. The restricted expression checker
does not license it as an ordinary expression. `denote_enclose` also
works with other expression profiles and their child handlers.

The [equation theorems](../../../Silmaril/Logic/Lem/Recursion/Source/Written/Thms.lean)
require the specified data and list primitives. `jobs` and `reaches`
account for every binding and every member input. `At.unfolding` relates
direct tree evaluation to one demand step at an arbitrary candidate
table. The existing `Group.mem_denote_iff` identifies least-graph
membership with success at some finite call depth. `At.finite` gives
the written equation there for any completion. `targets_iff` identifies
all written equations with the internal HOL, Isabelle and HOL4 model
conditions. Concrete HOL4 realization requires separated type operations
and injective constant names. With totality at every instance,
`assignment_iff` identifies the unique expansion over the given imports.
The ranked checker constructs this expansion.

Run `lake build --wfail +Silmaril.Logic.Lem.Recursion.Source.Written.Tests`.
The [positive and negative theorems](../../../Silmaril/Logic/Lem/Recursion/Source/Written/Tests.lean)
include parsing and job selection. One group calls through two other
members before descending on a list. A second demands its own answer
as a guard and negates it. It has a typed body, an empty least graph
and no total solution. An automatic termination request cannot admit it.
On these two sources [the pinned compiler](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd)
prints `Hol_defn` and `function (sequential,domintros)`. Its auxiliary
files use HOL4 `cheat` and attempt Isabelle `lexicographic_order`.
Emission supplies no termination certificate. The Lean proofs do not
rely on the auxiliary files or claim their native acceptance.

This contract covers direct unary clauses and matched list members
with the existing demand derivation. A curried fold, class-constrained
iteration, partial pattern miss or nominal installation needs its own
operand and model evidence.

### Curried functions at the original installation

Use [`Written.Curried.standardReader`](../../../Silmaril/Logic/Lem/Recursion/Source/Written/Curried/Read.lean)
as a `Reconstruction.Whole.InstallReader`. Its contract is `Curried.all t` and
its alignment law is `Curried.Matches t`. Combine it with an expression
reader via `Whole.Reader.union`, or specialize it with
`Whole.InstallReader.atTypes`. The component accepts only recursive jobs.
It relies on `Source.Governed` at that declaration. Inclusion alone would
allow an unrelated installer to give the same name another meaning.

For a single function, `job` checks distinct simple formals and enough
arrows in the installed scheme. The proof recovers the rule from the
installation's justification. The rule identifies each implicit dictionary,
the precise typed RHS or arm premises, and the whole output frame.
`Rule.named` locates the designated assignment at the canonical key in
that frame. A separate inversion covers several clauses without a saved
definition, including groups publishing just one name. The reader declines
a joined multi-clause fold with a saved body, complex formal patterns and
nonstandard supplemental policies. There is no general termination test.

The [row tree](../../../Silmaril/Logic/Lem/Recursion/Source/Written/Curried/Rows.lean)
has the original body as root. Formal slots are in application order, with
a dictionary first when present. Children represent the exact premises
in **declaration-rule order**, including generated currying and annotations.
The template retains the original pattern order and witnesses for shared
fallbacks. A branch selects its row and supplies the local recursive
function, dictionary and pattern arguments. The rank-based conditional has
four direct children, including the arguments to the guarded call.
These are declaration rules. They do not add an ordinary expression
lowering rule for a fresh global in the preceding world.

`Parts.unfold_eq` requires standard data and lists and a realization of
the chosen child profile. It compares both semantics at **any** candidate
function. `Parts` accepts mixed profiles with licensed lowering and exact
terms. Recovery from the erased installation uses the shared `Installed`
profile. Its default interpretation of an adapter boundary evaluates the
issued term. Independent child interpretations require their own realization
proofs. The dispatchers themselves use only child values.

The [target equivalences](../../../Silmaril/Logic/Lem/Recursion/Source/Written/Curried/Targets.lean)
use the original equations, including unreduced constructor applications.
Standard imports and the template's constructor law give uniqueness for a
compiled list fold. Numeric programs require their original validation or
rank hypotheses. The [ranked assignment theorem](../../../Silmaril/Logic/Lem/Recursion/Source/Written/Curried/RankedThms.lean)
requires totality over the old model. For unbounded iteration,
`unbounded_iff` requires the certified kernel. It characterizes every
assignment by completion of the least graph and equality across each
recursive edge outside the domain. The mathematical supply selects one
such completion. No termination directive or printer is trusted.

Run `make check CHECK_TARGETS="+Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Tests"`.
The kernel checks complete source coverage for the polymorphic
[foldl](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem)
with a later claim on both targets and the recursive job of a divergent
two-cycle. `Curried.observations` reports only recursive jobs of a larger
development. It makes no assertion about other declarations or claims.

### Equations at the primitive inputs of a linked development

Use [Source.Written.Inputs.standardReader](../../../Silmaril/Logic/Lem/Recursion/Source/Written/Inputs/Read.lean)
with Standard. The readers for the two library policies are
[Unfold.Written.Inputs.standardReader and orderedReader](../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Inputs/Read.lean).
Each preserves its existing contract and returns
`Standard.Denotation.Whole.inputLaw Development.pinned (Inputs.meaning t)`.
`Inputs.recovers` gives the previous alignment on those very trees.

For a [library setup](../../../Silmaril/Logic/Lem/Indreln/Source/Comparison/Standard/Defs.lean)
`c`, combine this callback with the other installation readers in `base`.

```lean
let recs := Recursion.Unfold.Written.Inputs.bundle c.rules c.prepared.types g
let R := (recs.union base).readerWith c.prepared c.incl 256 c.hooks
```

Here `g : Recursion.Unfold.Written.Governed c.rules` identifies the rules
that can authorize a recursive job. `Governed.standard p` and
`Governed.ordered p arb` cover the base selections. Apply
`Governed.unfoldr` to either proof for the guarded supplement.
[Tests.Supplements.governed](../../../tests/lem/recursion/Written.lean)
covers all combinations of the replay options. The callback uses the
checked installation's original premises, including the active expression
rules. It requires no list of function names. The
[combined client](../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Inputs/BundleTests.lean)
checks every job of the mixed fold and mutual group under both setups.

The input policy matters. A checked history can include saved definitions
and primitive installations in the same world. The
[assignment proofs](../../../Silmaril/Logic/Lem/Recursion/Source/Written/Inputs/Thms.lean)
distinguish three cases.

* For a saved fold, `addition?` checks the original embedding, new key,
  saved body and scheme, allowing trailing dictionary notes. `added_inputs`
  works under any primitive policy. The table is recomputed from the actual
  preceding model. Its equations require standard data and list operations
  and preservation of certified lexical cons. `RealizedRows.witness` supplies
  one interpretation of the original arm judgments. Any independently
  realized child profile for them has the same equation.
* For a primitive batch, `pinned_iff` uses the whole designated interpretation,
  including its reduct to the preceding world. This retains the certified
  group or rank and the original equations. Fixing only the new values
  need not preserve a recursive equation when imported operations change.
  For an accepted simultaneous group and standard data and lists, `group_iff`
  says exactly which fresh table works at changed imports.
* For [guarded unfoldr](#reading-recursive-jobs-with-guarded-library-imports),
  [at_inputs](../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Inputs/Thms.lean)
  only needs the policy to preserve that key on the prepared carriers
  and the check for absence of a saved body. Its guarded equation uses
  the allocated Maybe view and a correct incoming cons. The two contracts
  cannot authorize the same operand plan. Their type parameters or lexical
  slots differ. This disjointness justifies both implications in
  `Meaning.union`.

The [mixed file tests](../../../Silmaril/Logic/Lem/Recursion/Source/Written/Inputs/Tests.lean)
join the pinned polymorphic fold and a mutual even/odd group. At fixed
initial imports there is exactly one permitted input table. One target
model solves the history and realizes both installations. `mixed_goals`
proves both later assertions in every such model. For the fold alone,
every admitted starting model has this unique expansion of its inputs.
The [guarded target tests](../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Inputs/Tests.lean)
permit all old terms to vary on fixed carriers. Under `freshReference`
each input expands and the final target symbol agrees with the chosen
completion, including on the repeating producer. The caller supplies that
off-domain choice. The producer refutes the unguarded equation.

These results use the HOL4 and Isabelle/HOL model comorphisms. Uniqueness
concerns the input table for a given policy, supply and initial model.
No uniqueness of the target model or native proof replay follows.

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Lem.Recursion.Unfold.Written.Inputs.BundleTests"
PYTHONPATH=tests/lem python3 -B -m recursion.written
```

### Reading ordinary recursion inside a nominal policy

[`Unfold.Written.Local.input?`](../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Local/Read.lean)
takes a checked installation, its rule equality and `Owns` at its two
frames, scope, original declaration and publication. Use
`Owns.source h` for `h : Source.Governed r d.val`. For a whole file,
compose partial selectors by `Selector.union` and use `pinned?` or
`bundle`. Both entry points retain the primitive-input law above.
An inclusion into a larger policy alone cannot establish ownership.

The [nominal selector](../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Local/Nominal.lean)
excludes the written mutual rule by absence of scheme keys. A nominal
family has a root, so its list of scheme keys cannot be empty. It
excludes the collector and predicate rules by their required unary
head with a result annotation. This sufficient test also declines
ordinary annotated unary functions. The tests use the same policy for
a nominal walk, a polymorphic list function and a simultaneous list
group. Only the last two receive ordinary contracts. `Local.multiple`
separates the interpreted groups from checked joined list folds.
`Local.read?` declines groups with multiple clauses and saved bodies.
Use the [joined-clause reader](#reading-separate-equations-for-a-single-function)
or the [interleaved-clause reader](#reading-the-original-clause-bodies)
for those saved definitions.

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Lem.Recursion.Unfold.Written.Local.Tests"
```

### Bounded iteration and partial tail recursion

The [iteration rule](../../../Silmaril/Logic/Lem/Recursion/Iteration/Elaborate.lean)
handles a singleton with one frozen class requirement, a transformation
`f : A → A` and a state `x : A`. The bounded form also takes a leading
natural number. It matches zero and `j + 1` exhaustively. Zero returns
`x`. In the other arm a successful test returns `x`, and a failed test
calls the same function with `j`, `f` and an updated state. The unbounded
form has the same test and update without the budget.

The [checker](../../../Silmaril/Logic/Lem/Recursion/Iteration/Check.lean)
retains the exact beta-reduced terms and recovers the test and update
in a context containing only the dictionary, `f` and `x`. It checks the
conditional and the recursive oracle by typed identity. In all models
with standard Core data, `Certified.validates` proves the original arms
agree with these steps at **every** oracle. The demand analysis applies
to the normalized conditional with total imports. It gives no strict
evaluation theorem for expressions erased by beta reduction.

| Evidence | Consequence |
| --- | --- |
| A checked countdown | `Kernel.bounded_iff` identifies the unique expansion by induction on the budget. Exhaustion can return a state that fails the test. |
| A finite `Loop.Trace x y` | `Kernel.trace` identifies the result in `Group.denote`. `Loop.mem_graph` identifies the same result in the ordered least fixed point of the **graph** operator. `Kernel.depth` relates stack depth `j + 1` to budget `j` and the final test. |
| A total candidate agreeing with all finite traces | `Loop.guarded_iff` gives exactly the equation on the termination domain. `Loop.solves_iff` requires equal answers at each divergent state and its successor for the unrestricted equation. |
| Accessibility under failed tests | `Loop.domain_iff` characterizes termination at that state. With global well-foundedness `Loop.total_iff` gives uniqueness everywhere. |

Standard requires full predicates to install the unbounded form. It
quantifies over budgets, returning the state at the first hit or the
result type's designated point on divergence. This is a mathematical
interpretation. The executable profile rejects the unbounded rule,
including with an automatic termination request.
[`Kernel.completion`](../../../Silmaril/Logic/Lem/Recursion/Iteration/Partial.lean)
proves equality with the existing deep group's uniform completion.
[`Kernel.unbounded_iff`](../../../Silmaril/Logic/Lem/Recursion/Iteration/Targets.lean)
also describes the other solutions. The
[two-cycle example](../../../Silmaril/Logic/Lem/Recursion/Iteration/Examples.lean)
has no finite return, admits both constant answers, and refutes the
equation for the identity completion.

The [literal excerpts](../../../Silmaril/Logic/Lem/Recursion/Iteration/Sets/Defs.lean)
link [`Set.leastFixedPoint`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L668-L678)
and [`Set_extra.leastFixedPointUnbounded`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem#L146-L154)
with reduced imports on both mathematical selections.
[`Sets.value_eq`](../../../Silmaril/Logic/Lem/Recursion/Iteration/Sets/Thms.lean)
uses the linked `isSubsetOf (f x) x` and `union (f x) x`.
`Sets.trace_iff` relates the two named exports. These statements require
no monotonicity of `f` and do not identify its least fixed point.
[`Sets.after`](../../../Silmaril/Logic/Lem/Recursion/Iteration/Sets/Targets.lean)
preserves names and values under further linking. For general inputs,
`Source.standard_targets` supplies `Iteration.RealizedAt` for this rule.
`Arms.targets_iff` uses the original right sides with the symbol applied
to the current dictionary. `Arms.covered` constructs an expansion for
each admitted old model with standard data, and `Origin.portable` carries
the equations into admitted continuations. Simultaneous HOL4 realization
requires separated type operators and injective symbol names.

[Order laws](../../../Silmaril/Logic/Lem/Recursion/Iteration/Ordered/Thms.lean)
give a stronger conclusion. Supply an observation `v` into a
join-semilattice and an operation `F` there. `Loop.Grows` requires that
the test recognize `F (v x) ≤ v x` and that a failed test update the
observation to `F (v x) ⊔ v x`. Well-founded strict ascent then suffices
for termination. Separately, if `F` is monotone, a finite return is
the least pre-fixed point of `F` above the initial observation. On a
complete lattice this is the parameterized least fixed point of
`z ↦ F z ⊔ v initial`. [`Sets.domain_iff`](../../../Silmaril/Logic/Lem/Recursion/Iteration/Sets/Ordered.lean)
requires some finite budget to reach that value. The
[extended-natural example](../../../Silmaril/Logic/Lem/Recursion/Iteration/Ordered/Examples.lean)
has a fixed point at infinity and never reaches it from zero.

**Mathematical sets.** [`Sets.value_mathematical`](../../../Silmaril/Logic/Lem/Recursion/Iteration/Sets/Mathematical/Thms.lean)
identifies both literal exports at every element type and either dictionary
bit. It uses the [collection library's independent Set semantics](lem-collections.md#bounded-and-unbounded-set-iteration).
`Sets.grows` discharges the observation laws from the actual subset and
union imports. `Sets.trace_eq` identifies the entire partial graph with
`Library.Collections.Sets.Iteration.unbounded`. `Sets.finite_trace`
certifies a return at budget `b.ncard` when all newly reached elements
lie in a finite set `b`. This requires no monotonicity. On the domain,
`Sets.returns_least` gives the least closed extension if the decoded
transformer is monotone. Outside the domain the chosen value decodes to
the empty set.

[`Sets.hol4_after` and `Sets.isabelle_after`](../../../Silmaril/Logic/Lem/Recursion/Iteration/Sets/Mathematical/Targets.lean)
give the mathematical values of the translated terms after any extension
of the respective excerpt world. HOL4 requires the separation and naming
hypotheses above. These results concern the induced models.

**Native printer discrepancy.** The pinned HOL4 printer emits
`Hol_defn` for both functions. Its auxiliary scripts use `cheat` for
termination. Isabelle emits `fun` for the countdown, but redirects the
unbounded call to [`LemExtraDefs.unbounded_lfp S f`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L436-L438).
Its `while` guard asks whether the current set is a **proper** subset of
the initial set. It fails immediately at `S`. On the source domain,
`Sets.returns_seed_iff` gives agreement with that result exactly when
the initial source test succeeds. The link checks the printer metadata.
The target theorems concern the Core equations and induced models.

The [natural-number instances](../../../Silmaril/Logic/Lem/Recursion/Iteration/Sets/Mathematical/Examples.lean)
apply the named exports to two mathematical transformers.
`Sets.Examples.differs_from_seed` witnesses the discrepancy for doubling
modulo five. From `{1}` the source returns `{1,2,3,4}`. By contrast,
adjoining zero and taking successors from the empty set reaches `[0,n)`
at budget `n` and never passes the test. These instantiations reuse the
collection library's proofs. They do not establish that the separate
source expressions constructing the transformers have these meanings.

```sh
i=Silmaril.Logic.Lem.Recursion.Iteration
make check CHECK_TARGETS="+$i.Sets.Mathematical.Targets +$i.Sets.Mathematical.Examples +$i.Ordered.Examples +$i.Examples +$i.Tests"
```

### Literal and offset matches on a polymorphic function's nat argument

`Standard.linkSources` handles the original
[`List.genlist`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L567-L586),
[`List.replicate`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L593-L609)
and [`Num.gen_pow_aux`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L366-L375)
when their imports are available. These are three supported shapes of
recursion at a single type parameter. The recognizer uses the scheme
and the arms, independent of the function's spelling.

| Shape | What the checker verifies |
| --- | --- |
| `(nat → α) → nat → list α` | At zero return the empty list. At `j + 1` combine the element built at `j` and the recursive result at `j` with the same builder. |
| `nat → α → list α` | At zero return the empty list. At `j + 1` apply the actual cons constructor to the element and the recursive result at `j` and the same element. |
| `(α → α → α) → α → α → nat → α` | At zero return `a`. At one return `mul a b`. At `e = j + 2` call the same function with `mul`, the selected accumulator, `mul b b` and `e / 2`, in that order. |

The [source rule](../../../Silmaril/Logic/Lem/Recursion/NatMatch/Source.lean)
retains the ordered rows, the matched parameter, the offset binder and
the original annotated arguments. The active linker elaborates each
arm with the recursive function bound locally. The
[checker](../../../Silmaril/Logic/Lem/Recursion/NatMatch/Check.lean)
compares typed terms after beta reduction. An annotation on the
scrutinee or a literal must denote the builtin `nat`. For replication
the checker unfolds agreeing saved definitions, including the scoped
constructor. For the
power case it retains the actual Boolean test and verifies that both the
test and the decreasing input use only the exponent. It checks every
type argument in the quotient, including phantom arguments, before using
the [division observation](../../../Silmaril/Logic/Lem/Recursion/Ranked/Inspect.lean)
and the closed divisor. It never runs the predicate or multiplication
to check descent.

[`Program.Validates`](../../../Silmaril/Logic/Lem/Recursion/NatMatch/Defs.lean)
compares one unfolding at every type assignment and **every** candidate
for the recursive name. [`solves_iff`](../../../Silmaril/Logic/Lem/Recursion/NatMatch/Thms.lean)
identifies the unique total solution. For powers, the accumulator remains `a`
when the test is true and becomes `mul a b` otherwise. No algebraic
laws are needed. `square_eq_pow` gives `a * b ^ e` for a monoid and
a test agreeing with evenness for exponents at least two.

[`NatMatch.RealizedAt`](../../../Silmaril/Logic/Lem/Recursion/NatMatch/Equations.lean)
is the corresponding case of `Source.standard_targets`. The
[target equations](../../../Silmaril/Logic/Lem/Recursion/NatMatch/Targets.lean)
substitute the named function in the original arms. With standard Core
data, simultaneous satisfaction is equivalent to those equations. The
HOL4 model construction needs separated type operators and injective
symbol names. For the explicit `Arms.solutions` import contract,
`Arms.image` and `Arms.expansion` give exact coverage and unique
expansion on models validating a program. `Origin.portable` recovers
the name and target equations after subsequent installations when
the final model preserves the data operations.

For list generation, `combining` proposes a closed combining operation
from the typed step by replacing the builder and the recursive name
with constant functions. This handles both a resolved operation and
an inline expansion. Only equality of the **whole open step** with
the reconstructed template after beta reduction can certify the
operation. This check proves the mathematical unfolding. It gives
no bound on strict execution of expressions erased by beta reduction.
For any interpretation validating that template,
[`Genlist.solves_iff`][genproof] proves that `(List.range n).map mk`
satisfies the source equations for all builders and lengths at a
type assignment exactly when the operation appends its element at
the end. Every prefix and next element can occur. Termination itself
needs no law on the operation.

[The literal Standard files][gensource] supply `(++)`, `snoc`, the
Isabelle inline, `genlist` and both printer sites. `Genlist.linked_ok`
and `linked` prove successful linking and the range result at every
element type. `length` and `index` give its length and zero-based
lookup. `hol4_model` constructs an interpretation of the named
export given separated type operators and injective names.
`isabelle` interprets it in the induced frame. These proofs concern
the linked mathematical models. Equating a printer token with a
native operation still needs its backend contract. The
[regressions][gentests] change appending to prepending and check that
the order reverses. They reject a call on the whole input, an altered
builder, bad annotations and a gap in the offset patterns.

The [kernel examples](../../../Silmaril/Logic/Lem/Recursion/NatMatch/Examples.lean)
prove the named exports under both selections. They use Standard for
the list excerpt and a smaller scalar policy for the power excerpt so
that the kernel can reduce the carrier conversions. The latter uses
Num's actual division and remainder and equality by two comparisons.
The [Standard regressions](../../../Silmaril/Logic/Lem/Recursion/NatMatch/Tests.lean)
exercise dictionaries, a non-associative operation, a changed test and
rejected calls. See the [pinned Num replay](lem-numbers.md#checking-the-mathematical-interpretation)
for whole-library coverage. These are equations in the pure term model.
They do not certify evaluation order in a native compiler or discharge
foreign printer obligations.

### Signed powers

The original [rational](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L1505-L1511)
and [real](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L1686-L1693)
powers use a signed exponent. For a positive exponent they multiply
the recursive result by the base. For a negative exponent they divide
the recursive result by the base. Both recursive calls move one step
towards zero, decreasing `Int.natAbs`.

The [source rule](../../../Silmaril/Logic/Lem/Recursion/Signed/Source.lean)
checks the entire annotated body with the pending monomorphic scheme
bound locally. The [checker](../../../Silmaril/Logic/Lem/Recursion/Signed/Check.lean)
verifies both conditionals, the identity of the recursive binder, the
unchanged base and the operand order. It requires closed base operations
and checks the two zero and two unit integer constants. It follows
agreeing definitions and verified projections to the actual integer
comparison, subtraction and addition. The
[equality check](../../../Silmaril/Logic/Lem/Recursion/Ranked/Equality.lean)
compares the instantiated comparator with Leibniz equality over a
certified full quantifier. The checker never runs that quantifier or
the base multiplication and division. Unsupported operator shapes and
missing observations cannot certify descent.

* [`Program.solves_iff`](../../../Silmaril/Logic/Lem/Recursion/Signed/Thms.lean)
  identifies the unique solution when the exponent carrier is `Int`
  and the original unfolding agrees for **every** recursive oracle.
  `Program.map_solution` allows a different base representation through
  any map preserving the initial value and both binary operations.
* [`Signed.RealizedAt`](../../../Silmaril/Logic/Lem/Recursion/Signed/Equations.lean)
  is a case of `Source.standard_targets`. The closed equation substitutes
  the exported name into the complete checked term.
  [`targets_iff`](../../../Silmaril/Logic/Lem/Recursion/Signed/Targets.lean)
  characterizes satisfaction in the induced HOL and Isabelle families
  and the HOL4 realizations with separated type operators and injective
  names. The explicit `solutions` contract covers exactly the admitted
  predecessors that validate a program on an integer exponent carrier.
  Each expands uniquely. `Origin.portable` follows the name and equation
  through later installations in models of the continued contract.
* [`run_rational` and `run_real`](../../../Silmaril/Logic/Lem/Recursion/Signed/Powers.lean)
  apply the [numerical power theorems](../../../Silmaril/Logic/Lem/Library/Numbers/Powers/Thms.lean)
  when the initial value is one and the base operations have the indicated
  meanings. A HOL4 rational inverse of zero can be arbitrary. It affects
  negative powers of zero. Standard chooses zero.

The [kernel examples](../../../Silmaril/Logic/Lem/Recursion/Signed/Examples.lean)
recover both named functions from the original signatures and clauses.
They fix the carrier table for kernel reduction and supply a short
prelude of explicit method aliases. The HOL4 rational example leaves
the inverse of zero open. Run `bash tests/lem/recursion/replay.sh` for
Standard regressions with the full predicate model. The
[upstream Num replay](lem-numbers.md#checking-the-mathematical-interpretation)
checks declaration and assertion sites with mathematical supplies.
Acceptance does not prove every assertion or validate a native printer.

### A changing accumulator and a quotient

Consider the pinned [`stringFromNatHelper` and `stringFromNaturalHelper`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/string_extra.lem#L40-L67).
The first takes `nat`, the second the distinct nominal type `Num.natural`.
On the prepared scalar carriers both represent unbounded natural numbers.

```text
val stringFromNatHelper : nat -> list char -> list char
let rec stringFromNatHelper n acc =
  if n = 0 then
    acc
  else
    stringFromNatHelper (n / 10) (chr (n mod 10 + 48) :: acc)
```

Use `Standard.linkSources` with the required definitions and instances in scope.
For the original `Basic_classes.Eq` instances, supply the full predicate
interpretation. [`Digits.nat_eq` and `Digits.natural_eq`](../../../Silmaril/Logic/Lem/Recursion/Ranked/Digits.lean)
identify both qualified exports with `Library.Strings.digits` on every
input and suffix, for either target selection. These kernel proofs link
the original helper blocks with a short prelude of explicit method
aliases and the [fixed scalar catalogue](../../../Silmaril/Logic/Lem/Recursion/Examples/Catalogue.lean).

The [source rule](../../../Silmaril/Logic/Lem/Recursion/Ranked/Source.lean)
requires a fresh monomorphic signature, two distinct unannotated parameters,
an outer conditional and a saturated, unqualified self call in the else arm.
The active policy checks the guard, return expression, next key and update
in the original two-parameter scope. Only the guard and key must be
independent of the accumulator. In the demand group the recursive call
returns a function, to which the update is applied.

The [checker](../../../Silmaril/Logic/Lem/Recursion/Ranked/Check.lean)
requires the next key to apply a closed binary operator to the first
parameter and a closed divisor. It [follows saved definitions](../../../Silmaril/Logic/Lem/Recursion/Ranked/Inspect.lean)
for up to four rounds, checking symbol identities, beta reduction and
first-field projections. The numeric basis certifies the input carrier
and the actual division operator. The closed divisor must evaluate to a
number greater than one. There are two ways to establish descent.

* For a comparison of the key with a closed constant, `equalityCall`
  uses the same [Leibniz equality check](../../../Silmaril/Logic/Lem/Recursion/Ranked/Equality.lean)
  as signed powers. If recognized, the constant must denote zero.
  The guard then holds exactly at rank zero. [`Rank.loop_eq` and
  `Arms.zeroTable_eq`](../../../Silmaril/Logic/Lem/Recursion/Ranked/Guard.lean)
  justify executing the decidable zero test and the three original
  arms without running the guard's quantifier. The resulting table
  equals the unique reference expansion on all type assignments.
* Otherwise the checker runs the original guard at zero. If that stops,
  the installed function keeps that guard, including any positive inputs
  at which it stops. This path requires an executable guard for replay.

In either case, on the recursive branch `Nat.div_lt_self` proves descent.
Neither the name of a method nor a termination directive certifies it.

* [`Arms.valid_iff`, `equations` and `unique`](../../../Silmaril/Logic/Lem/Recursion/Ranked/Thms.lean)
  identify the group equations with the curried equation and construct
  the unique expansion from a rank. The general
  [`quotientRank`](../../../Silmaril/Logic/Lem/Recursion/Ranked/Quotient.lean)
  permits a varying divisor and a representation map into `Nat`.
* [`Origin.forms` and `defines`](../../../Silmaril/Logic/Lem/Recursion/Ranked/Targets.lean)
  recover formation of the original conditional and its value when the
  data operations are standard. `Source.standard_targets` includes
  `RankedRealizedAt` at the final runtime reduct. The HOL4 witness uses
  a separated type library and injective constant naming.
* For changed imports use `Development.solutions` on the group.
  `Origin.portable` transports its equations along a later history.
  `Origin.expansion` gives uniqueness and coverage for each admitted
  old interpretation with a rank. The unchecked generic `World.model`
  uses the distinguished point for this batch. Neither that placeholder
  nor a table frozen at the original runtime guarantees the equation
  after reinterpretation.
* [`Arms.decimal`](../../../Silmaril/Logic/Lem/Recursion/Ranked/Decimal.lean)
  additionally requires stopping **exactly** at zero, returning the
  represented accumulator there, division by ten and prepending
  `Library.Strings.digit` on positive inputs. For any solution and
  represented suffix it gives `digits n suffix`. At zero the result is
  the suffix. For positive inputs [`digits_eq`](lem-strings.md) gives
  `numToDecString n ++ suffix`. `digit_code` bounds the character
  argument to 48 through 57. The wrapper handles zero separately.

Run `bash tests/lem/recursion/replay.sh /path/to/lem` to check the five
pinned file hashes and [link a selection](../../../tests/lem/recursion/Digits.lean)
with Standard. It uses Bool, Basic_classes, the Num instances, List's
cons and the two String_extra helpers. It checks the original recursive
installations, rules out replacement by numeric primitives and evaluates
14 input and suffix pairs per helper and selection. The interpreter has
no predicate evaluator. Changing the digit offset changes the output.
Changing the stopping constant to one fails admission. The
[executable dictionary tests](../../../Silmaril/Logic/Lem/Recursion/Ranked/Tests.lean)
also exercise a guard that stops at positive inputs. This finite replay
does not establish correctness of all upstream imports or backend printers.

For a contract that also **requires termination after reinterpretation**,
use [`Development.totalSolutions`](lem-development.md#recursive-installations).
[`Arms.total_iff_rank`](../../../Silmaril/Logic/Lem/Recursion/Ranked/Coverage.lean)
proves that existence of a natural rank is exact for these groups.
In the reverse construction the rank is the least successful call
depth for the key. This semantic result makes no completeness claim
for the bounded quotient checker.

`Rank.pullback` transfers a rank along a map on keys. Every candidate
call must map to a reference call with the corresponding next key.
Early stopping is allowed. To compare values, `Arms.related` requires
both equations, a rank on the reference side, matching guards and
relations preserved by the selected base, key and accumulator operations.
It compares only related arguments. In the
[nominal example](../../../Silmaril/Logic/Lem/Recursion/Ranked/Examples.lean),
a Boolean tag flips at each division. Projection to the number commutes
with evaluation. Replacing division by ten with division by one instead
admits infinitely many equation solutions and no terminating expansion.

### A guard, two shrinking lists and a ranked final argument

The three helpers in [Word](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L31-L201)
use the existing recursion adapter. Each check uses the active expression
rules and typed imports of the world immediately before the declaration.
The termination directive adds no evidence.

| Original function | What the checker establishes |
| --- | --- |
| `boolListFrombitSeqAux` | The outer test and return cannot use the recursive function. The remaining match consumes the list tail. The count may change arbitrarily. |
| `bitSeqBinopAux` | In the two left-cons rows each call consumes the left tail. In the left-nil, right-cons row it keeps the left list empty and consumes the right tail. The double-nil row is independent of the recursive function. |
| `boolListFromNatural` | The then branch calls the local function on an updated accumulator and a smaller quotient. The else branch returns the original expression. |

[Guarded.lower](../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Guarded/Check.lean)
checks the outer expressions before introducing any head or tail name.
It closes over the original parameters up to the written arity, even
when the result is a function. A signature proposed from the inner
match must also type both outer expressions. In Word the element
remains polymorphic.

[Boundary.lower](../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Boundary/Check.lean)
uses two distinct list positions in a curried type. It accepts the
four disjoint constructor pairs in the order shown in Word, with
distinct binders in each row. For an empty left argument,
[`Checked.boundary_iff`](../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Boundary/Thms.lean)
identifies the restriction of any solution with the right fold.
The proof uses a second `Spine.Uses` derivation at the actual typed
nil constructor. The left fold then uses that right fold as its base.
Calls on the left tail can supply any right argument. This criterion
does not cover arbitrary decreases of the sum of the two lengths.

For both list rules, [`Template.solution_iff` and `targets_iff`][orderedthms]
use the standard Core data and list operations at every assignment.
Other imports can change, in which case the row expressions are
interpreted again. The resulting value need not be the same.

[Ranked.Accumulator](../../../Silmaril/Logic/Lem/Recursion/Ranked/Accumulator/Source.lean)
shares the checked indexed binding shape with signed powers. Its
monomorphic type is `a → i → a`. Without a pending specification,
a typed index and a prepended element can suggest the accumulator
type. It rechecks the entire right-hand side with the recursive
name in scope, then checks the conditional and both call positions
in the typed term. Neither the guard nor the next key can depend
on the accumulator. Division must resolve to a certified unsigned
quotient with a closed divisor greater than one. The executable
guard must skip the call at zero. Admission requires no arithmetic
law for the update or the return.

For a different interpretation, [`table_eq`, `determines` and
`targets_iff`](../../../Silmaril/Logic/Lem/Recursion/Ranked/Accumulator/Targets.lean)
require correspondence of one unfolding for every candidate and
a decreasing rank for the new imports. They identify the installed
value with the least total group expansion in the original argument
order. `Source.standard_targets` retains the checked source premise
and the three target conditions on the final runtime reduct. Arbitrary
replacements for the imported division need not admit this rank.

The [list examples](../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Boundary/Linked.lean)
prove the Standard two-list export equals a zip with independent
padding, for every Boolean operator. On fixed scalar imports the
guarded export truncates or pads at every element type. Its Boolean
instance solves the original Word functional. The [digit example](../../../Silmaril/Logic/Lem/Recursion/Ranked/Accumulator/Linked.lean)
uses the same independent Word uniqueness law for digits on fixed
scalar imports. It returns the reversed initial accumulator followed
by the little-endian bits of the remainder. These proofs use named
excerpts with a small prelude. [Standard regressions](../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Boundary/Tests.lean)
also check renamed exports and reject changed calls. A successful
whole-file replay alone does not prove these equations for different
imports, discharge assertions or validate native printers.

### Uniform polymorphic list groups

The [Standard file hook][source] accepts mutually recursive unary list
functions with the same ordered type parameter names in their preceding
signatures. Each call within the group must preserve the entire assignment.
For example, save this group in `parity.lem`.

```lem
val f : forall 'a. list 'a -> bool
val g : forall 'a. list 'a -> bool
let rec f l = match l with [] -> true | x :: xs -> g xs end
and g l = match l with [] -> false | x :: xs -> f xs end
```

The [two-file test](../../../Silmaril/Logic/Lem/Recursion/Source/Written/UniformTests.lean)
uses `lem_standard%`, `lem_whole%` and `lem_goal%` for both selections.
It proves the imported `lemma two : forall x y. Parity.f [x; y]` for
every element type, and transfers it together with `Parity.g [[true]]`
to the mathematical targets. A second group has interleaved clauses
and two independent parameters. A third returns functions. Its Lean
export satisfies `g [p, q, r] x = r (p x)` for any type and input.
Pinned Lem accepts these groups separately with `-hol` and `-isa`.
Emission does not prove termination or the claims in either stock prover.

```sh
lake build --wfail +Silmaril.Logic.Lem.Recursion.Source.Written.UniformTests
```

The first pending signature proposes `ps`. [`Source.check w s t fuel d ps`][sourcecheck]
checks each member against that exact scope. Omit `ps` for the existing
monomorphic entry point. `Accepted w s bs ps` records the source rows
and the rank check for a `Signature ps.length k`. The simultaneous
scope, match arms and [whole-file contract](#original-bodies-of-simultaneous-groups)
all retain `ps`. A change of type arguments on a recursive edge fails
even when the member's result type stays the same.

For any preceding model with standard data and lists,
`Written.Inputs.group_iff` identifies the unique fresh table satisfying
the written equations at every type assignment and local environment.
`Written.targets_iff` identifies those equations with `GroupTargets`.
Use [`EquationCompiler.recursive_iff`](lem-link-equations.md#validate-installations-in-the-final-target-model)
for inputs surviving a suffix. `HigherOrder.run_group` identifies
the same solution under the checked decrease. The separate
[higher-order source rule](#passing-the-recursive-function-as-an-argument)
allows an escaping recursive value with a proof of dependence.

The group needs identical parameter order and names, the clause shapes
below and a successful combined decrease check. For class prefixes and
permutations see [qualified groups](lem-mutual-classes.md).
Recursive calls at changing type arguments are outside the list rule.

### Fresh mutual list names

The preceding `val` declarations in the parity example are optional.
[Pinned Lem](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1830-L1855)
allocates one local type per distinct name and equates the types of
all its clauses before applying specifications.
The [Lean checker](../../../Silmaril/Logic/Lem/Recursion/Source/Unsigned/Check.lean)
separates two operations.

* `Unsigned.propose` runs by default for a mutual list job with
  missing signatures. It collects constraints across the clauses
  and any pending signatures, then uses the existing unifier.
  A list pattern constrains the domain. An unconstrained helper
  argument alone gives no reason to choose a list.
* `Unsigned.check w s fuel span bs ps adds` checks a particular
  typing. Supply pairs of names and signatures for **exactly** the
  missing members in first-occurrence order. To use them in a file,
  pass [`Unsigned.hooks p supply`](../../../Silmaril/Logic/Lem/Recursion/Source/Unsigned/Standard.lean)
  to `Parsed.link` or `Elaboration.linkFilesWith` at `p.rules` and
  `p.types`. The supply sees the original scope and declaration.
  `none` leaves the default in place. A bad explicit proposal fails.

Both paths recheck the original clauses, annotations, calls and rank.
The [private scope](../../../Silmaril/Logic/Lem/Recursion/Source/Unsigned/Defs.lean)
preserves preceding signatures and visible bindings. Fresh names must
be available and unshadowed, with all type parameters recoverable and
unambiguous tuple grouping. Publication uses the original keys and
adds no source declarations. Success gives a typing and unique solution
at that typing. It does not establish principal types or complete inference.

[`Written.named_targets_iff`](../../../Silmaril/Logic/Lem/Recursion/Source/Written/Thms.lean)
finds each public symbol after any subsequent extension. If the old
reduct of a final interpretation has standard data and lists, the
written equations hold for every clause, type assignment and local
environment iff the simultaneous table is the ranked expansion of
that reduct. The same criterion characterizes `GroupTargets` in
internal HOL, Isabelle/HOL and HOL4. HOL4 realization requires a
separated type library and injective names. `Accepted.portable`
supplies the expansion for models admitted by the group's solution
contract and the subsequent installations.

The [tests](../../../Silmaril/Logic/Lem/Recursion/Source/Unsigned/Tests.lean)
prove the imported parity claims under both selections using interleaved
clauses. They also supply the scheme
`forall 'a. list ('a -> 'a) -> 'a -> 'a` for an annotated group that
the default proposal declines. The [optional replay](../../../tests/lem/recursion/unsigned.py)
checks the exact emitted definitions and client claim files at the pin.
It does not execute prover scripts. In particular the HOL4 auxiliary
termination script contains a placeholder.

```sh
lake build --wfail +Silmaril.Logic.Lem.Recursion.Source.Unsigned.Tests
PYTHONPATH=tests/lem python3 -B -m recursion.unsigned
```

### Monomorphic groups

In the monomorphic case of the [group checker][sourcecheck], every
name has an arrow signature with no parameters in the simultaneous scope. Each
has a single list argument. Use two clauses or one binding with an immediate match
on its argument. In either spelling, each member needs one nil and
one cons in either order. A helper can instead bind the whole argument
in one clause.

```text
val all_true : list bool -> bool
let rec all_true input = match input with
  | [] -> true
  | h :: t -> if h then all_true t else false
end
```

The outer match supplies the two patterns. The nil arm retains
`input`. The head and tail must be distinct variables. Either one
may shadow `input` in the cons arm. Clauses for different members
can interleave, and members can use different spellings.
Results may differ between functions. In a split, every call must pass
the original tail. Use a tail call, bind the answer with `let`, or supply it directly
as the final argument of an ordinary application such as
`combine x (fold xs)`. An explicit `if` evaluates its guard, which
can itself make calls, and demands only the selected arm. Both arms
must pass the decrease check, even under a constant guard.
The checker rejects incomplete clauses, calls on previous answers
and uses of group members as first-class values. Previously installed
symbols and nominal types are visible. Other adapters' expression
rules are unavailable on the provisional table. Reservations apply
to the scrutinee and arm expressions, including during rank-one
inference. Nested matches in arm expressions are unsupported.

A whole-input helper can call a member with a split, or another helper
that appears earlier in the group. It must pass the original variable.
For example, the first call below keeps the list intact and the return
call goes back to `every` on a shorter list.

```text
val every : list bool -> bool
val scan : list bool -> bool
let rec every xs = scan xs
    and scan xs = match xs with
      | [] -> true
      | x :: ys -> if x then every ys else false
    end
```

For a group of `k` members, [`Group.height`][check] is
`(k + 1) * rank input + priority member`. The priority is zero for
a split, or the member's one-based index for a helper. The order of
first appearance determines the indices. A cycle of whole-input calls
fails even with an automatic termination directive. So can an acyclic
chain written in an unsupported order. [`ranked_decreases`][ranked]
proves strict descent of this measure for all old models and all type
assignments. `ranked_of_structural` and `Accepted.expand_structural`
show that the original strict checker still suffices and its results
are unchanged. The [three-member example][sourcetests] exercises
two whole-input calls, a recursive guard and a strict tail decrease.

The checks yield complementary guarantees.

- [`Accepted.defines`][sourcethms] accounts for every binding. It gives
  the canonical symbol, the linker's original typed right-hand sides,
  scope derivations in the installed world and the defining equations.
  Separate clauses need standard scalar primitives. Matched inputs
  also need the standard list constructors. Both laws hold in the
  file runtime. [`Demand.eval`][demand] uses the scalar hypothesis for
  the conditional and allows an arbitrary table of recursive answers.
  `Body.run_choose` proves the demand order even for missing answers
  in bounded execution. `Row.equation` works in any validating expansion
  with these scalars.
- For a [matched input][cases], `Cases.run_value` shows that substituting
  nil or the reconstructed cons for the whole input preserves each
  original arm's value. `Cases.first_index` identifies the winning
  row at its original zero-based position, including in a cons-first
  match. `Cases.covers` establishes coverage in the common pattern
  library. Direct equations are disjoint. `Rows` witnesses the pairing
  of every original equation with its checked clause in either order.
  `Cases.equation` applies to any validating expansion with the two
  standard libraries.
- The [declaration policy][hooks] specifies correspondence of the clauses
  and totality of the least partial graph. Its executable primitives use
  bounded evaluation and are proved equal to well-founded evaluation.
  The policy itself does not mention the structural checker.
- For a successful development using this policy, `Source.declared`
  starts from an active occurrence at a lexical path in the input files.
  It recovers the installation and identifies the reduct of the **final**
  runtime with the interpretation at that declaration. For these groups
  this is the least total extension. `requested` shows
  that an active `termination_argument` resolves to an existing function
  and leaves this runtime unchanged. Neither mode discharges a decrease.
  Under a shared policy, `declaredIn` and `requestedIn` require
  `Governed` for the node. Inclusion alone cannot rule out a second
  component assigning a different meaning to the same source text.
- [`Declares.realized`][sourcetargets] transfers the equations for the
  final reduct to internal HOL and the coherent Isabelle/HOL model.
  HOL4 realization needs a separated library and an injective naming
  of **all** symbols, including generated primitives.
  [`Examples.linked_targets`][linkedtargets] applies this result to
  the parsed example above. `Examples.linked_countermodels` refutes
  its closed assertion in both generated target families using the
  final runtime and the HOL4 library's automatic names. It needs no
  external naming assumptions. `Accepted.entails_iff` preserves and
  reflects old-sentence consequence when adding the generated
  internal HOL equations. The checked rank works over all old
  models, including ones that interpret old primitives differently.
- For open imports, [`Development.accepted_bijective`][admission]
  constructs the unique admitted expansion of each old model using
  the group's clause relation. [`Accepted.portable`][sourcetargets]
  recovers the names, the same expansion and the three target witnesses
  in the reduct of any admitted continuation. Use `Accepted.defines`
  with the scalar and list hypotheses above to interpret the original
  source expressions. Standard's designated runtime uses a pinned
  installation policy.

The lower-level `Source.admit` also recognizes canonical zero and successor.
The unary entry `Source.check` and `hooksIn` reject numerical patterns.
Standard's separate `NatMatch` and `Iteration` routes above interpret
the checked literal and offset rows using canonical Core naturals.
Pinned Lem imposes [numeral, ordering and subtraction constraints][pnum]
on an additive pattern. The parser and a `nat` annotation alone cannot
supply evidence for these instances. The canonical routes do not prove
agreement for arbitrary replacements of those instances. The linked
Core checker below has no such source resolution obligation.

Standard also supplies its class log and scalar inclusion to
[the simultaneous group checker](../../../Silmaril/Logic/Lem/Recursion/Source/Naturals.lean).
For unary zero/successor clauses it checks the visible library methods
and the ordered instance search. Bounded unfolding must identify the
selected fields with the included numeral conversion, comparison and
subtraction. `Methods.split` proves that zero denotes zero and that the
offset test binds `y` exactly on input `y + 1`. Shadowed operators and
unrecognized field implementations are outside this rule.

Each missing signature needs a Boolean literal base and a domain fixed
by a typed zero or by passing the predecessor directly to a member with
a known natural domain. The candidate `nat -> bool` is private to the
group. `Inputs.key` preserves every lexical key and `Inputs.pending`
preserves every earlier signature. The original clauses
must typecheck and the combined rank must decrease. This is a restricted
proposal with no claim of principal inference. The [manual's mutual
group](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/own_lem_files.md#L84-L96)
negates both cross-calls. With the stated bases, `even` stays true and
`odd` stays false. [Tests](../../../Silmaril/Logic/Lem/Recursion/Source/NaturalTests.lean)
cover both prover profiles, nested groups and altered dictionaries.

The [regressions][sourcetests] exercise mutual recursion across a file
import, target selection, nested modules, binder shadowing and rejection
paths. For the interleaved list clauses in `alternating`, the pinned
HOL4 and Isabelle printers emit deferred definitions. The OCaml printer
leaves repeated bindings, which `ocamlopt` rejects. Writing one
`match` per member in the OCaml input permits a separate execution
comparison. The file hook links both spellings. Both members agreed
with the match-based OCaml output on all 511 Boolean lists of length at
most eight. See the [OCaml pattern compilation test][ocamlpat].

### Curried structural functions

The same adapter uses [`Spine.lowerWith`][spinelower] for a single binding
with variable parameters and an immediate match on a list parameter.
It accepts a preceding `val` or checks an inferred scheme for a
two-row match with variable binders. For example,
Lem’s [left fold][listfold] updates its second argument and decreases
its third.

```text
val foldl : forall 'a 'b. ('a -> 'b -> 'a) -> 'a -> list 'b -> 'a
let rec foldl f b l = match l with
  | [] -> b
  | x :: xs -> foldl f (f b x) xs
end
```

Exactly one nil row can occur anywhere among the cons rows. Grouping
parentheses are transparent. [`Split.scan_nil` and `Split.scan_cons`][spinetargets]
recover the empty arm and preserve the first successful result of any
cons-row scan that misses the empty pattern. Each remaining row must
match cons. The rows must all use the same tail name. For example, the [token traversal][standardtests]
handles `Skip :: xs`, `Item b :: xs` and finally `_ :: xs`.
The wildcard overlaps both earlier rows. Removing it leaves `End` uncovered.
The result can itself be a function. The tail may reuse the matched
parameter's name, as in `match xs with [] -> … | x :: xs -> … end`.
The head may instead bind that name if it does so in every cons row.
The cons arm then loses access to the whole list. Its exported function
still takes a list at the original position. All other pattern and
parameter names must be distinct. The pattern cannot bind the function's
own name. Each recursive application must use the current type instance
and reach the selected position with the original tail. Other arguments
may vary. The [typed check][spinecheck]
tracks the tail under lambdas and local lets. It rejects a captured or
shadowed tail, an escaping partial application before the selected
position, and any recursive use in the nil arm. Both sides of a guard are
checked. This translation gives total function values. It makes no claim
about evaluation order, cost or stack usage in an executable backend.

[Equations on the final list argument](../../../Silmaril/Logic/Lem/Recursion/Spine/Clauses.lean)
can use the same spine when a function has leading parameters or
matches a structured head. Simple unary groups retain their
least-graph checker. `Clauses.Input` relates the original group to
one match. `Clauses.Rows.bodies` preserves the right sides in order,
including repeated occurrences. Every clause must have the same
function and unannotated leading parameter names. The cons patterns
share one tail name. The match uses that name for the list, so the
nil body must be a literal or empty list under optional parentheses,
blocks or type ascriptions. The existing split checks coverage,
shadowing and descent. The declaration and target theorems retain
the relation to the original clauses.

When the nil body has this closed form and the earlier proposals
fail, `Spine.Infer.closed?` uses constructor patterns, annotations
and the visible types of operators across all rows. Every call
shares one monotype, and the solver must determine even hidden
instantiations. A bare numeral imposes no choice of carrier. All
original expressions and dictionaries are checked at the resulting
type.

[The OCaml Light environment example](../../../Silmaril/Logic/Lem/Recursion/Spine/Environment/Thms.lean)
links the original [`num_tv` and `shiftE`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L1322-L1332)
on both targets. Its two-constructor binding type and observable
`shiftEB` make the cutoff testable in isolation. The kernel
theorems identify the counted constructor with the actual export
`EB_tv` and characterize each output at its original position.
Only type variables strictly to its right contribute to the
cutoff. The example uses the linked natural addition and numeral
instances. A regression changes addition to the left projection
and checks that the result changes.

```sh
lake build --wfail +Silmaril.Logic.Lem.Recursion.Spine.Environment.Thms +Silmaril.Logic.Lem.Recursion.Spine.Environment.Tests +Silmaril.Logic.Lem.Recursion.Source.StandardTests
```

- [`Spine.Step`][steps] records exactly two typed premises. The common
  linker checks both in the preceding world with a local recursive
  parameter. No recursive value is installed during inference. This
  keeps the original imports, dictionaries and nested pattern checks
  available. The second premise is a function of the head. It contains
  all cons rows in source order. The generated lambdas for unannotated
  variables use the exact domains from the signature. The active policy
  checks reserved forms, patterns, annotations and the original bodies.
  [`Plan.compile`][local] inspects the recursive parameter before
  global substitution. It tracks each variable under binders and proves
  the same `Uses` judgment on the substituted term as the Core checker.
  This avoids reducing a cast between extensionally equal nominal type
  arguments. `Spine.lower` remains available without expression hooks.
- [`Origin.arm_value`][spinetargets] proves that substituting the fresh
  global and restoring a shadowed parameter agrees with evaluating
  the checked arms for **any** candidate function. `Origin.targets_iff`
  characterizes the resulting source equations by target satisfaction
  when the list constructors are standard.
- [`Compiled.valid` and `Compiled.unique`][spinethms] give the original
  curried equations and uniqueness over every old model. Length descent
  supplies the smaller function, and `Uses.eval` needs agreement only at
  the tail. `Compiled.correct` identifies the result with well-founded
  evaluation of the same group.
- The [closed body][spinefold] uses Core's right fold on a pair of the
  suffix and the smaller function. When the list is first, `Focus.share`
  binds the application of the smaller function to that suffix once
  per step. Nested pattern projections can then reuse its value.
  Arguments after the list can still vary. The checker permits a
  call only at that suffix, so sharing preserves the value of the
  entire step. A strict evaluator can compute an unused suffix even
  when a guard stops the search. The proof concerns total Core values
  and gives no guarantee about evaluation order or cost.
  If there are arguments before the list, the fold retains the
  original function. The file hook publishes the body by ordinary
  definition extension. [`Compiled.implements`][spineimpl]
  characterizes the solutions at **all** carriers and type assignments
  with standard data and list primitives. The declaration rule also
  retains the derivation checking recursive uses.
- [`Origin.first` and `Origin.covers`][spinetargets] relate the arm
  semantics to the outer list split. For a patterned head or several
  cons rows, [`Source.standard_heads`][standardtargets] also recovers
  the aligned, covering head matrix and each checked body. In the
  designated runtime at every type assignment and every candidate
  recursive function, the value for a cons is the **first** matching
  value with the focused argument restored. `Pattern.Linker.Aligned.winner`
  identifies that source row and its binder environment.
- `Origin.portable` takes a compiled
  declaration, a later extension and a model of the resulting development
  with standard data and list primitives. It recovers the canonical name
  and the original equations in the reduct and all three targets.
  The equations fix the matched argument on both sides and quantify all
  remaining arguments by function equality. Named HOL4 models require a
  separated type library and an injective constant link.
  `Origin.portable_of_implements` applies directly to the semantic
  body witness recovered from `Spine.RealizedAt`. At changed imports
  it interprets the same checked Core operations. To retain a particular
  dictionary or constructor interpretation, preserve its import contract.

The [regressions][spinetests] use [pinned List declarations][listlib]
for `(++)`, `reverseAppend`, `map_tr`, `foldl`, `foldr` and `filter`.
The external `List.(::)` import requires the exact rank-one signature.
A cons *expression* still [resolves an operator][exprcons]. Missing
imports and incorrect signatures fail. The client instantiates `map_tr`
at different input and output types and observes the order of results.

The [Standard tests][standardtests] link the following additional
excerpts for both prover selections.

| Pinned source | What the client exercises |
| --- | --- |
| [`count_map` and `map`][countmap] | Natural numeral, comparison and addition instances. Starting at 4999 crosses the threshold for switching to `map_tr`. Descent is on the second argument. |
| [`splitWhile_tr`][splitwhile] | A shadowed tail, a changing accumulator after the matched argument and a pair of lists as the result. |
| [`unzip`][unzip] | A pair pattern inside cons, a tuple let and two independently instantiated element types. |
| [`find` and `mapMaybe`][listlib] | Optional results, an exhaustive nested constructor match and an imported polymorphic type. |
| [`Either.partitionEither`][either] | A tuple let binds the recursive answer. The nested match routes different element types into two lists. |

The clients supply small import modules with the required signatures
and instances. They omit unrelated library declarations. The
examples traverse user datatypes **in lists**. The
automatic decrease check does not admit descent via a datatype child,
curried mutual recursion or unresolved numerical descent.

#### Reading separate equations for a single function

Use [Spine.Clauses.Written.bundle](../../../Silmaril/Logic/Lem/Recursion/Spine/Clauses/Written/Read.lean)
when a recursive job publishes one function with several clauses and
a saved fold. Supply the issuing policy's hooks and Standard component.

```lean
let rows := Recursion.Spine.Clauses.Written.bundle p inc hooks
let recs := (Recursion.Unfold.Written.Local.bundle pick p.types).union rows
```

The second reader rechecks the joined list match and the decrease at
the same type instance. It compares the whole saved definition after
mapping every old symbol through the actual extension. It grants no
miss permissions. The [operand projection](../../../Silmaril/Logic/Lem/Recursion/Spine/Clauses/Written/Defs.lean)
uses the checked head function. A variable lambda has one child.
A pattern function has one child per head row in source order,
including overlapping patterns. The projection removes the generated
lambdas and restores the closed nil body at the position of its
original pattern. The nil context includes an unused parameter for
the input list. The closed-base restriction above prevents capture.

[Reading.bodies_eq](../../../Silmaril/Logic/Lem/Recursion/Spine/Clauses/Written/Thms.lean)
identifies every located operand of the original declaration.
`Reading.meets` preserves the local conditions of each projected
tree, so it inherits the lowering and evaluation theorems.
`Reading.unique` and `Reading.targets_iff` compare the equations
on the source trees with the unique fold table and the three target
judgments. They require standard data and lists and a realization of
the expression rules. The designated interpretation supplies these
hypotheses. `Reading.runtime` identifies the solution with the
published symbol. [Reading.valid](../../../Silmaril/Logic/Lem/Recursion/Spine/Clauses/Written/Contract.lean)
permits any primitive input policy. The target judgments use the
reduct to the predecessor together with that symbol's table. As in
`Spine.Arms.Targets`, the HOL4 construction needs a separated library
and an injective name map. These are model comparisons.

The [kernel regression](../../../Silmaril/Logic/Lem/Recursion/Spine/Clauses/Written/Tests.lean)
reads two signed groups with a flag before the list. One is
polymorphic. The other has a nil row between competing cons rows.
The environment regressions above also require both original
groups, including all five bodies, in the signed, unsigned, reordered
and changed-dictionary runs. With the unchanged OCaml Light root,
all 17 imports, the nominal and relation adapters, and field hints
from the pinned compiler, the combined reader above found eight
list jobs and all 11 of their bodies on each selection. This is an
executable observation. The other 27 recursive groups require
different readers.

```sh
n=Silmaril.Logic.Lem.Recursion.Spine
make check CHECK_TARGETS="+$n.Clauses.Written.Tests +$n.Environment.Thms +$n.Environment.Tests"
```

### Inferred signatures and the last element of a list

[The pinned helper and wrapper][destsite] have different names. The
pending `val dest_init` constrains the wrapper only. For the unsigned
`dest_init_aux`, [`Spine.Infer.propose`][inferrec] builds one monotype
for all calls, generates constraints with the existing rank-one
resolver and generalizes the unifier's result. Unresolved operators
and numerals may contribute no constraints. The proposal is only a
type hint. Both complete arms must check under the active policy at
that single scheme, then pass the usual descent proof.
`Specification.pending` rules out overriding a pending type. Inference
requires a fresh local key and unambiguous tuple grouping. The recursive
local can shadow an ordinary opened value from another module.
It is incomplete and gives no principality guarantee.

For a single cons row with simple head and tail binders, both rows
contribute constraints. For more complex heads or multiple cons rows,
the proposer uses only the parameter types, list scrutinee and empty
row, and requires a scheme with no free type variables. It uses the
same empty-row split as the checker. The remaining rows keep their
source order. The active checker must still establish coverage, type
each arm, and verify every recursive use at the bound tail.

The [integer reader in Word](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L173-L179)
has typed parameters, returns the accumulator at nil and matches
`true` and `false` at cons. [BitReader.checked and inferred](../../../Silmaril/Logic/Lem/Recursion/Spine/BitReader/Defs.lean)
use the parsed binding and the existing Word integer site with its
future name removed and no pending signature.
[`fixed`, `read_eq` and `determines`](../../../Silmaril/Logic/Lem/Recursion/Spine/BitReader/Thms.lean)
identify the emitted fold with the unique solution of that site's
typed functional. It accumulates `2 * acc + bit` from left to right
for any integer seed. The proof uses the site's arithmetic and
numeral interpretations. The [Standard tests](../../../Silmaril/Logic/Lem/Recursion/Spine/BitReader/Tests.lean)
exercise both selections with a short numeric prelude and check
reordering, renaming and rejected mutations.

The [literal source][destdefs] includes the original `reverseAppend`,
`reverse`, helper and wrapper, and the `Maybe` declaration. It
shortens the imports and selects only these definitions and the scoped
cons signature. [`Spine.DestInit.linked_ok`][destproof] checks both
Standard selections. At **every** element type, `linked` splits
`acc.reverse ++ y :: xs` into its prefix and last element. The proof
reconstructs the list from the result by induction on the third
argument. `dest_init_nil` and `dest_init_snoc` give the two source
laws using the constructors of the same link.

`no_self` and `body_value` concern the saved fold. `hol4_body`
requires a standard type interpretation and agreement on the imports
used in that fold. `after` transports the wrapper through later linker
extensions. `hol4_generated` and `isabelle` interpret the saved wrapper
in constructed target models, including the checked helper. These
results cover the mathematical translations. The native backends
emit `Define` and `fun` for the helper with its automatic termination
request. For `mapiAux`, which has no request, they emit `Hol_defn`
and `function (sequential,domintros)`. Neither directive supplies
the proof of descent here.

The [regressions][desttests] exercise `findIndices_aux` and `mapiAux`
with annotated counters and their original wrappers, the grouped
constructor patterns of `catMaybes`, and overlapping cons rows.
They check both kinds of shadowing and reject repeated nil rows,
incomplete matches, ill-typed operations and reconstructed inputs.

### Partitioning a list of sums

The [literal files][partinput] retain the [nominal declaration and
printer sites][sumtype], the [recursive function][either], its
termination request, HOL rename and Isabelle replacement. The only
source import is the signature of `List.(::)`. [`Spine.Partition.linked_ok`][partition]
proves both Standard links succeed. `printers_eq` identifies the
selected function tokens. The decrease is on the tail bound by the
outer match. Dropping an inner arm or recursing on the whole list
fails even with the automatic termination request.

`inject_eq` identifies the two exported constructors with the
[library sum view][sumview]. `linked_sum` proves that the exported
function returns the two lists obtained by filtering for each tag
and keeping its payload. It preserves order and repetitions, at
every pair of carriers. `linked` covers arbitrary nominal inputs.
`after` transports the result through any checked extension.
`agrees_iff` characterizes agreement with a foreign interpretation
by the three [`sum_partition` clauses][sumpart]. The
[native library checks](lem-structural.md#checks-in-the-two-native-kernels)
address the emitted scripts separately.

`no_self` checks that the stored fold references no global at the
recursive scheme. `hol4_body` needs standard types and agreement
only at the instances used in this fold. `hol4_generated` constructs
a fresh ground definition using the automatic name supply.
`hol4_model` realizes the exported symbol at all ground instances
given separated type operators and injective names. `isabelle`
computes the encoded value of the checked fold in its generated frame.
These statements use the carriers allocated for this source slice.

### Curried comparisons of two lists

The [four comparison functions][comparisons] match two lists after
one or two method arguments. In these functions the [checker][orderedcheck]
reads four disjoint rows in order. The first three test
nil/nil, nil/cons and cons/nil without binding variables. The last
binds both heads and tails. Parentheses around the tests are allowed.
Each column must name a distinct parameter of list type. The columns
can be in either order among other parameters. Each row retains all
original parameters. Only the last has the four extra binders.

`MatrixShape` records the source patterns, scopes and column positions.
The decreasing argument is the **first column** of the match. Every
recursive use must supply its bound tail at the corresponding argument
position. Other arguments can change. The same residual list test
also implements the second column of zip.
[`matrixValue`][matrix] evaluates the original row selected by the two
constructors, with an arbitrary candidate for the recursive name.
[`Template.targets_iff`, `solution_iff` and `Plan.portable`][orderedthms]
apply with standard data and lists. No law about the supplied methods
is needed for the row equations or termination.

[`Ordered.Compare.linked`][literalcomparison] identifies the literal
`List.listEqualBy` together with the original [Boolean conjunction][booland]
in both Standard links. At every element type it implements
`Classes.Examples.listEqualBy`. By `structural_iff` the result recognizes
mathematical equality of lists exactly when the method recognizes
equality of elements. An always-true method can equate distinct
singletons. `after` preserves the algorithm through checked extensions.
`no_self` checks the saved body. `hol4_generated` and `isabelle`
give its value in generated target interpretations. `hol4_body`
requires standard types and agreement on the instances used by the body.

The [clients][comparisonclient] exercise all three lexicographic
comparisons, the ordering datatype and the checked Boolean operators.
They test a reversed column order with a changing argument between
the two lists. The lexicographic examples have the general row theorem
and finite runtime checks. No order law, external printer contract or
successful link of the entire List module follows. A single `([], _)`
can cover the first two cells. [`Opening.shared`][orderedshape] requires
one source arm, and the checker shares its elaboration. Other overlaps
and permutations of the four tests are outside this rule.

### Structural recursion with a class constraint

The original [`List.isPrefixOf`][prefixsource] matches a pair of lists
with a shared opening row. [`List.allDistinct`][distinctsource] matches
one list and calls the qualified `elem` on its tail. Their signatures
require `Eq 'a`. The recursive name in each body has the plain function
type. The exported Core symbol takes a dictionary first.

`Standard.linkSources` passes the existing class component's note map
to `Recursion.Source.hooksUsing`. [`Qualified.lower`][qcheck] checks
the pending signature against one frozen class and parameter at the
canonical key. Each child uses the ordinary expression rules with the
dictionary and recursive name in scope. Substitution supplies the same
dictionary to the oracle, including under inner binders. The spine
checker then verifies descent on the bound tail. It rejects a surviving
use of the oracle in the nil row or at the original list. This rule
covers one function and one constraint, with a single list split or
the two-column matrix above. Polymorphic recursion remains outside
the checker.

For an unsigned singleton, [`Qualified.Basis`](../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Qualified/Guard.lean)
also admits a constraint witnessed by a homogeneous binary guard.
One operand is a function parameter. The other is a cons head or
a local bound in a successor arm. The operator must be unshadowed,
visible as an overload, and have exactly the required signature in
the preceding class inventory. Every quantified parameter must occur
in the operand type. The local name has no pending ordinary or
qualified signature. Planning reserves the qualified spelling, and
installation publishes the checked requirement for subsequent uses.
A signed slot always keeps its frozen requirement.

`Spine.Infer.annotated` reads a fully annotated telescope using shared
rigid parameters. Otherwise `Qualified.inferSlot` uses the rank-one
solver with the plain signatures of visible operations. Only the
proposed type crosses into the active checker. The original arms still
require typing and descent in the predecessor world. The guard alone
supplies no termination evidence. A changing state in a countdown
requires the disjoint zero and successor split and the certified tail
call of `Iteration`.

[`Clauses.selected`][qdefs] interprets the checked rows directly at a
candidate function and dictionary. [`Clauses.step_eq`][orderedthms]
justifies substitution for every candidate. `Template.solution_iff`
identifies the unique solution. `Slot.recorded` gives the published
qualified scheme. `Clauses.portable` follows the new symbol and the
source and target equations through later declarations and primitive
imports. It requires an admitted final model with standard data and
list operations. These equations need no equality law.

The [literal programs][qinput] and [proofs][qlists] distinguish two
imports. With just the bare class, both algorithms use the dictionary's
first method. In the second program the pinned [Basic_classes inline][eqinline]
selects structural equality on both targets. This program uses the full
mathematical predicate supply. For either import, each algorithm
recognizes the mathematical relation on all lists **if and only if**
the selected method recognizes equality on elements. Singleton pairs
and two-element lists witness necessity. `prefix_iff` and `distinct_iff`
discharge this condition for the inline.

`Op.identity` checks both final keys and qualified schemes. `Op.after`
preserves the observed algorithms. `Op.no_self` excludes references of
the exported scheme from each saved body. `Op.hol4_generated` and
`isabelle` interpret these bodies in generated target models. Given
separated type constructors and injective symbol names, `hol4_model`
realizes both named exports simultaneously. These results concern
linked excerpts and the translated Core terms. The native printer sites
have [separate contracts](lem-lists.md).

### Recursive utilities in the PPC memory model

[The PPC example](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefUtils.lem)
has four active recursive declarations. [`Examples.Machine.linked_ok`](../../../Silmaril/Logic/Lem/Recursion/Examples/Machine/Defs.lean)
checks their literal source together with reduced imports on both
mathematical selections. [`found` and `named`](../../../Silmaril/Logic/Lem/Recursion/Examples/Machine/Exports.lean)
recover their canonical keys, lowered types and constraints.

| Source | Constraint | Decrease |
| --- | --- | --- |
| `opt_map` | none, two rigid type parameters | second argument, nested Maybe match |
| `fix` | `SetType α` | first argument, natural predecessor |
| `pos_in'` | `Eq α` | first argument, list tail with increasing index |
| `take` | none | second argument, list tail after a nonrecursive guard |

[`value_eq`](../../../Silmaril/Logic/Lem/Recursion/Examples/Machine/Thms.lean)
proves equality of the entire functions at every type assignment in
these two links. The [observations](../../../Silmaril/Logic/Lem/Recursion/Examples/Machine/Meaning.lean)
use the actual nominal Maybe and set views.

- `opt_map f xs` keeps the payloads of `Just` in order, including duplicates.
- `fix n f x` stops on inclusion or after `n` updates by union.
  Exhausting the budget need not produce a fixed point.
- `pos_in' xs e i` adds `i` to the first matching index, or returns `Nothing`.
  The inline replacement in Basic_classes selects structural equality
  for every supplied dictionary.
- `take n xs acc` returns `(acc.reverse ++ xs.take n, xs.drop n)`,
  including for zero or a bound larger than the list.

The [numeric proof](../../../Silmaril/Proofs/Logic/Lem/Recursion/Examples/Machine/Numbers.lean)
checks the literal payload in the preceding world, the selected instance
and the named primitive's source job. Every arithmetic operation is
identified at its actual type assignment. The list proofs use induction
on the input. The countdown proof reuses the bounded set iteration law
without a finiteness or monotonicity premise.

`after` preserves the named values under any checked extension.
[`hasBody` and `no_self`](../../../Silmaril/Logic/Lem/Recursion/Examples/Machine/Programs.lean)
recover the three closed fold bodies and exclude references at their
own schemes. The fourth program names the designated bounded iterator.
`hol4_generated` and `isabelle` identify the resulting translated
programs in their induced interpretations. `hol4_model` realizes all
four named values together, for arbitrary ground substitutions, given
separated type constructors and injective symbol names.

The [controls](../../../Silmaril/Logic/Lem/Recursion/Examples/Machine/Tests.lean)
vary the dictionary in a downstream module and reject invalid calls,
a conflicting signature and a gapped split. The commented unbounded
definitions in the example introduce no jobs. The pinned HOL4
auxiliary printer uses `cheat` for all four termination proofs.
Isabelle prints `lexicographic_order` requests. The Lean certificates
use neither printer result.

Build the linked values and both sets of controls with

```sh
lake build --wfail +Silmaril.Logic.Lem.Recursion.Examples.Machine.Thms +Silmaril.Logic.Lem.Recursion.Examples.Machine.Tests
```

### Searching for a write with no clause for the empty list

The pinned [`find_r` and its caller](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefInstructionSemantics.lem#L425-L434)
illustrate the difference between termination and coverage. Both calls
recurse on the tail, which shadows the original list. The error for an
empty list is commented out. There is no source result if the list has
no matching write, including when all writes are to other registers.

Use [`Recursion.Spine.Search.extend p inc prior`](../../../Silmaril/Logic/Lem/Recursion/Spine/Search/Adapter.lean)
to select the result carrier's point on exhaustion. This is a separate
opt-in. Strict Standard rejects the missing clause. The rule accepts
a fresh monomorphic function of two arguments, exactly two ordered
cons patterns and a binary constructor with a certified inverse.
The original `key = query` guard must lower in the lexical scope. The
first row returns the second field on success. Both remaining paths
must pass the shadowing tail and the unchanged query. A closed Core
right fold builds functions of the query. The constructor test precedes
selection, and the guard chooses a function before applying it.

[`Searcher.Finds`](../../../Silmaril/Logic/Lem/Recursion/Spine/Search/Defs.lean)
describes the first hit by constructor image and the selected guard.
It has no empty-list case. [`first_iff`, `returns` and `completion`](../../../Silmaril/Logic/Lem/Recursion/Spine/Search/Thms.lean)
identify the winning occurrence and characterize *all* total functions
satisfying the two clauses. At a fixed query each such function uses
its own empty-list value whenever the search is exhausted. Any function
of the query supplies a valid fallback. Fixing the point on empty inputs
uniquely determines the installed function.

[`Search.recover? p b name inc hooks`](../../../Silmaril/Logic/Lem/Recursion/Spine/Search/Linked.lean)
finds the installation in the typed file schedule. It rechecks the
original guard in the world immediately before that job and compares
the entire mapped fold with the saved public body. `Linked.meaning`,
`result_iff` and `targets` describe the export and the two induced
target readings. `Linked.equalKeys?` separately checks the argument
order and the selected dictionary using `Ranked.equality`. With this
evidence, [`domain_eq`](../../../Silmaril/Logic/Lem/Recursion/Spine/Search/Equality.lean)
says that the domain consists exactly of lists containing a constructor
image with the requested key. The other theorems allow even asymmetric
comparisons.

With the [Storage import profile](../../../tests/lem/examples/Storage.lean),
extend the combined adapter and retain the inclusion for recovery.

```lean
let prior := partials.combine types i.rules.1.symm
let inc := i.trans (Component.left (b := Unavailable.Signatures.rules t ["MachineDefTypes"]) i.rules.1.symm)
let hooks := (Recursion.Spine.Search.extend cfg.prepared inc prior).hooks
let incl := inc.trans (Component.right (a := Recursion.Spine.Search.rules cfg.prepared.patterns t) inc.rules.1)
```

The pinned Isabelle printer emits both cons clauses, `function
(sequential,domintros)`, `by pat_completeness auto` and an auxiliary
[termination request](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L3040-L3048).
These commands do not establish that the external prover accepts the
files or chooses the same point. The HOL4 selection of these imports
fails upstream on [`lxor`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefValue.lem#L117).

The [executable controls](../../../Silmaril/Logic/Lem/Recursion/Spine/Search/Tests.lean)
use a small action type and vary the comparator, the calls and the
signature. Run them with

```sh
make check CHECK_TARGETS=+Silmaril.Logic.Lem.Recursion.Spine.Search.Tests
```

#### Reading the partial search in Whole

Add [`Search.Written.bundle p std enabled hooks`](../../../Silmaril/Logic/Lem/Recursion/Spine/Search/Written/Read.lean)
to a Whole bundle with `union`. Supply the issuing Standard component,
the inclusion `(Search.rules p.patterns t).Included r` in the active
policy and that policy's hooks. For the composition above, use

```lean
let enabled := Component.left (D := cfg.prepared.types)
  (a := Recursion.Spine.Search.rules cfg.prepared.patterns t) inc.rules.1
let search := Recursion.Spine.Search.Written.bundle cfg.prepared incl enabled.rules hooks
```

An enclosing policy can compose both inclusions. The reader checks the
publication and compares the saved body after mapping every old symbol
through this installation. It grants no other pattern completions.
[`Subject.Match`](../../../Silmaril/Logic/Lem/Recursion/Spine/Search/Written/Defs.lean)
needs only the original layout and the lexical constructor's scheme.
The guard is a child tree over the bound key and the unchanged query.
The match applies the candidate to the shadowing tail only when the
constructor or guard fails. `Reading.lowers` justifies the guard as a
premise of the recursive declaration rule.

* [`rows_iff`, `hit` and `exhausted`](../../../Silmaril/Logic/Lem/Recursion/Spine/Search/Written/Thms.lean)
  characterize the original tree for every fallback. All solutions
  agree on the first hit. At any exhausted input every result is
  attainable, even with a constant fallback.
* [`targets_iff`](../../../Silmaril/Logic/Lem/Recursion/Spine/Search/Written/Contract.lean)
  translates the combined nonempty equation with the installed symbol
  on both sides. The HOL and Isabelle families and each separated,
  injective HOL4 link satisfy it together exactly when the symbol
  satisfies the source equation for some fallback at each type
  assignment. There is no translated nil equation.
* `Reading.valid` gives the saved equation under any primitive-input
  policy. Source uniqueness with the result type's point and the
  target comparison require standard data, lists and pattern
  operations, the [constructor inverse](../../../Silmaril/Logic/Lem/Recursion/Spine/Search/Written/Views.lean)
  and realization of the guard profile. `reference` and `designated`
  discharge those premises at the issuing world. `Reading.runtime`
  identifies its unique point completion.

The same test module kernel-checks a renamed search and strict rejection
on both selections. A replay with all 33 imports and the intact PPC root
read the single search and certified equality on registers with
[the example policies](../../../tests/lem/examples/Recovery.lean).
The HOL4 replay required the explicit word-operation recovery policy.

### Paired lists, reconstructed tails and wrappers

For [`List.zip`][zip] and [`List_extra.zipSameLength`][zipsame], the
[ordered checker][orderedcheck] accepts a pair of list parameters in
declaration order. The first row matches two cons patterns. An
optional row matches two empty lists. A final wildcard is required.
Each row retains both inputs. The pattern names and the parameters
must be distinct. The first list supplies the smaller argument and
the second argument may vary. The wildcard is checked in the outer
scope, even when an imported name matches a cons binder.

[`Template.Equations`][ordereddefs] selects an original checked row
by the two constructors. In particular, a short input to
`zipSameLength` can reach `failwith` under an already constructed
prefix. The [library equations][extraeq] leave that value open. The
designated list value of `failwith` is empty. This supplies no
guarantee that a target printer or an executable exception agrees
on unequal lengths.

For [`List_extra.last` and `init`][lastinit] the rows match a
singleton, at least two elements, and the empty list, in that order.
The recursive argument `x2 :: xs` is smaller than `x1 :: x2 :: xs`
**if the resolved operator constructs a list**. The
[checker][reconstruct] compares the saved definition of `List.(::)`
with Core cons at its full scheme. It then compares each proposed
replacement in the typed term, shifting both patterns of variables
under every binder. Equal spelling, a different head or a shadowed
tail cannot justify a decrease. The tail introduced for the fold
is inaccessible to the source checker. The unreduced term and the
proof of equality in the long row stay in the declaration witness.
The empty row retains the original error message.

[`splitAtAcc`][splitat] decreases its third argument. Its `let rec`
wrapper `splitAt` has no recursive occurrence. For a whole right-hand
side with a list domain the checker recovers a term in the old
fragment and publishes it directly. A genuine recursive occurrence
cannot pass that check. The termination directive supplies no evidence.

[`Spine.Ordered.Template.targets_iff`][orderedthms] equates target
satisfaction for the **unreduced** terms with the row equations for
any candidate and standard
data and list primitives. `Source.standard_targets` returns
`Ordered.RealizedAt` for these forms, including the expression
derivations, the structural certificate and the semantic body witness.
`Ordered.Plan.portable` transports that witness through later
extensions. It needs the two primitive laws and `Template.Laws` in
the final reduct. For a reconstructed tail the latter requires that
the scoped constructor still means cons at every type assignment.
`Template.runtime_laws` supplies this proof for the linked runtime.
The paired and whole forms impose no additional law.
`Template.solution_iff` identifies the unique expansion satisfying
the original rows under these laws.
The [Standard clients][orderedtests] include the selected printer
declarations and a nonempty mismatch value that detects accidental
truncation or capture. With external replacements omitted, pinned
Lem emits `Hol_defn` and `function (sequential,domintros)` for
`last`, `init` and `splitAtAcc`. It emits `Define` and `fun` for the
two zips and the `splitAt` wrapper. These modes supply no evidence
about termination or agreement on the error branches.

The [literal zip proof][literalzip] replays the parser, the declaration
checker and both Standard file links in Lean's kernel. `Zip.linked`
identifies the exported value with `List.zip` at every pair of element
types. The proof supplies `List.zip` as a solution of the original
checked rows and uses uniqueness to identify the closed body.
`Zip.targets_iff` characterizes the solutions in the small declaration
frame with standard data, lists and the named constructor.
`Zip.hol4_model` constructs a model for the **exported** symbol at
every ground instance of a separated library with injective names.
`Zip.isabelle` gives the encoded value of the same symbol from the
Isabelle selection. These theorems concern the linked interpretation.
The selected name `List.zip` in an external Isabelle installation
still requires its own library contract.

The [List_extra replay][literalextra] uses the same literal declarations
in the executable regression and the kernel proof, with two signature
imports. `ListExtra.targets_iff` fixes the data and list primitives,
the constructor and the string literals in the small frame. It leaves
the interpretation of the named `failwith` open. The unique solution
uses the [existing library functions][extraeq] with the original UTF-8
message at the result type. `zip_failure` describes the mismatched suffix.

`ListExtra.linked_ok` and `linked` identify the three Standard exports
for both selections. The proof uses the scalar adapter's realization
of the imported `failwith`. Here `last []` returns the element type's
distinguished point, `init` is `List.dropLast` and `zipSameLength`
is `List.zip`. `hol4_model` realizes all three exports together under
the same naming hypotheses as for zip. `isabelle` computes their
encoded values. These choices do not establish external printer
agreement on empty lists or mismatched lengths.

### When `List_extra.unfoldr` has finite outputs

The [original definition](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list_extra.lem#L161-L168)
asks a producer for the next item and state. If it always returns
`Just (y, x)` at state `x`, the equation requires a finite list to
equal itself with `y` prepended. No choice of an undefined value can
satisfy it.

[`Unfold.rejected`](../../../Silmaril/Logic/Lem/Recursion/Unfold/Equations.lean)
checks the Standard diagnostic under both selections. The [source
slice](../../../Silmaril/Logic/Lem/Recursion/Unfold/Defs.lean) retains the
original signature and body with the `Maybe` datatype and scoped
`List.(::)` signature as imports. `planned` identifies the recursive
job. `body.lowers` checks the whole right-hand side with the recursive
name local. For any candidate `g`, `step_eq` proves that it returns
`[]` on `Nothing` and `y :: g f z` on `Just (y, z)`. `after`
transports this open term through further checked imports.

* `domain_iff` identifies accessible seeds with finite traces ending
  at `Nothing`. [`collect`](../../../Silmaril/Logic/Lem/Recursion/Unfold/Domain.lean)
  runs with an accessibility certificate for just one seed.
* For a fixed producer, `wellFounded_iff` characterizes existence of
  a solution at **all** its seeds. The successor relation has the
  next state first. Output length gives a decreasing measure in the
  converse direction. `certified_iff` identifies the unique outputs.
* [`targets_iff` and `realize`](../../../Silmaril/Logic/Lem/Recursion/Unfold/Thms.lean)
  compare the fresh function to the checked unfolding under an
  explicit [domain predicate](../../../Silmaril/Logic/Lem/Recursion/Unfold/Targets.lean).
  They characterize agreement on every finite trace and construct a
  model with arbitrary off-domain values. The predicate and unrestricted
  completion are classical. Both induced families are covered. A
  simultaneous HOL4 model uses separated type operators and injective
  symbol names. `no_isabelle` and `no_hol4` refute the **unguarded**
  equation in the induced Isabelle family and at every agreeing
  standard HOL4 ground instance.

[`Unfold.Map`](../../../Silmaril/Logic/Lem/Recursion/Unfold/Examples.lean)
uses the tail as the next state and applies a supplied function to
the head. `wf` certifies this producer. `run_step` checks the
executable against the source, and `target_value` gives `List.map`
in every guarded interpretation.

This guarded equation is available separately from Standard's
declaration policy. It adds no automatic admission rule. On this
slice the pinned compiler emits [deferred definitions](#what-the-lem-backends-request)
in both targets. The Lean results concern the stated models and
make no claim about equivalence with a native prover's domain
predicate or the success of its termination tactics.

### Reading recursive jobs with guarded library imports

[Unfold.Written.standardReader and orderedReader](../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Read.lean)
are Whole installation readers. Use the first with `Unfoldr.rules` over
Standard and the second with the HOL ordered-set supplement underneath
that rule. Their shared `contract t` and `law t` combine the
[curried reader](#curried-functions-at-the-original-installation) with
the guarded contract. `Governed` restricts both plain and operand-bearing
rules at recursive declarations. The ordered-set rule contributes no
recursive jobs. Only the existing `List_extra.unfoldr` opt-in can
authorize the guarded clause. Neither reader changes the linker.

The [tree](../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Tree.lean)
reads the two formals, pending polymorphic scheme, recursive key, visible
cons symbol, ordered constructor keys and pair binders in the original
scope. Its match has three children. The scrutinee and empty arm use
the formal context. The emitting arm adds the item and successor.
All references, applications, cons and the empty list use ordinary
expression rules. Only the match needs an interpretation of the
allocated Maybe group. No opaque operand interpretation is needed here.

With that realization and standard behavior of the visible cons,
[guarded_iff](../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Thms.lean)
identifies the guarded tree equation with agreement on finite traces.
`expansive` extends each such model. `determined_iff` proves that all
guarded assignments agree at exactly the accessible inputs. At any
other input two assignments can return the empty list and a singleton.
`total_iff` requires well-founded descent for an equation at **every**
seed of one producer. `Installed.after` preserves the source equation
and lookup through further file extensions.

At the pinned imports [checked_step](../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Targets.lean)
compares the tree with the independently elaborated open term at
every candidate. `targets_iff` transfers the guarded equation to the
target models above. `guarded_only` pairs the actual linked assignment
with a counterexample to its unguarded equation.

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Lem.Recursion.Unfold.Written.Tests"
PYTHONPATH=tests/lem python3 -B -m recursion.written
```

The [replay](../../../tests/lem/recursion/written.py) accepts a local Lem
repository as an optional argument. It fetches the pin and compares all
52 recursive installation groups in 29 unchanged library files with the
written declarations on both selections. It excludes
[Transform's unbound alias](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem#L213).
It uses the shared mathematical, word and guarded supplies and the HOL
ordered-set supplement. It requires the [primitive-input readers](#equations-at-the-primitive-inputs-of-a-linked-development)
for every group, without evaluating
the linked functions. This inventory does not certify every other job,
printer equivalence or the truth of the files' claims.

### Well-founded descent on user datatypes

For a linked group use [`Nominal.order`][nominal] with a realization of the
[datatype family][family] at fixed size and type arguments. Project each
call to the sort and value of its structural argument. Other arguments
can change. `Nominal.child_wf` uses simultaneous induction on all
sorts. [`Occurs`][occurs] follows declared child positions inside
products and lists. External fields contribute no children. For example,
in Lem's [predicate tree][cpp], a branch in a list of name/branch pairs
is a child. The name and the predicate stored in a leaf are external.

`child_select` needs a successful constructor test and an occurrence in
a selected field. A total selector for the wrong constructor could
return the original value. To use `Group.extendWF`, prove
`Group.Decreases` for the resulting order at every type assignment.
This covers mutual calls and all continuation results. Descent is
relative to the realized family and to the interpretation of the
operations that compute the call arguments.

The [linked binary-tree example][countdef] translates the two clauses of
[`to_num_bintree`][bintree] by hand. Its Core function takes the tree
followed by the counting method and addition operation. A node demands
both children and combines their answers in order. A leaf applies the
method to its payload. At every carrier and for arbitrary methods,
[`Count.compute_eq`][count] proves agreement with the datatype library's
independent fold. `Count.targets` realizes the lowered Core equations.
Given the specified interpretation of the datatype operations,
`Count.targets_iff` characterizes these target equations by both
constructor clauses at every type assignment. The HOL4 naming
hypotheses are the same as for list groups.

The [Standard client][counttest] checks the actual datatype schema and
uses the imported Boolean and natural `Count` methods, natural
addition and trees constructed by parsed expressions. The results are
2 and 15. Adding a constructor invalidates the certificate.

### Substitution and reduction in Out10

The pinned [Ott-generated test][out10] type-checks on both selections.
Both reference printers then stop at `ctx_app_arg` while trying to
generate `eval : input -> output`. Lem selects [pure output by
default][puremode]. Its [pure compiler][purechoose] uses undefined
failure and warns before choosing only the first of several alternatives.
Neither printer emits a program for this input.

Use [`Recursion.Examples.Out10.linkRefuted p fs`][outchecked] with
the ordinary mathematical preparation and the original inputs to
record this case separately from strict links and pattern completions.
The result type is `Check (Refutation p fs)`. The added hooks act only
in Out10. No extra foreign definitions or guesses about a missing
result are needed. `r.origin` identifies the active source job.
`r.site.unresolved` and `r.absent` establish that `Out10.eval` is
unavailable in the final public namespace and both runtime tables.

- `r.site.written` recovers the original branch trees and
  `r.site.substitution` recovers the nominal fold and its equations
  for `tsubst_term replacement name subject`. Recursive calls descend
  into the lambda body or the two application children. The first two
  arguments remain available in each arm. `Nominal.Mutual.hooksUsing`
  requires an equality proof for any replacement implementation.
  [The executable specialization][outexec] expands saved terms and
  recognizes the closed Leibniz comparison on byte strings. The
  substitution still uses the scoped equality instance and `List.elem`.
- [The relation adapter][outadapter] checks the complete original
  batch, including the mode, and a second batch without the requested
  function. Both indexed blocks must equal the same independently
  written [three rules][outrules], including both value guards and
  the exact earlier symbols. The original job and request survive.
  The second batch supplies the least predicate, all three witness
  constructors and the optional checker. Structural equality on the
  actual nominal fields lets the checker compare child endpoints.
- [`Site.exact`][outthms] equates the final public `reduce` with
  membership in the least relation. `Site.beta` needs just the
  linked value test on the argument. `Refused.impossible` rules out
  the internal single-rule pure mode. Independently, `only_app`
  and constructor disjointness give `Site.noTotal`. A variable
  cannot step, so **no total function always returns a successor**.
  This allows weaker contracts such as returning an option or
  restricting the domain. Neither is the requested pure selector.

The substitution checks shadowing but does not freshen binders.
Let `x` and `y` be distinct and let `u = λx.y`. The linked value
guard accepts `u`. Substituting it for `x` in `λy.x` yields
`λy.(λx.y)`. The free `y` of the replacement is now bound.
[`Site.capture?`][outcapture] decides these facts on the actual
symbols for the one-byte names `x` and `y`. A hit proves that even
the variable and lambda free-variable laws alone preclude general
free-variable preservation. `Site.capture_step` proves the
corresponding beta step in the public predicate. This counterexample
uses an open value and says nothing against a law restricted to
closed replacements.

[`Exact.targets`][outtargets] identifies the compiled least-predicate
body with the public symbol on all inputs in the induced HOL4 and
Isabelle/HOL models. `NoTotal.targets` excludes a total selector there.
`Captures.targets` transports the substitution counterexample using
the linked symbol in the parent interpretation. These results do not
certify an external printer or prover run.

To read the two installations, use [`Out10.Written.bundle p`][outbundle]
with `Out10.standard p` and `(Out10.adapter p).hooks`. The callback
at line 29 reuses `Nominal.Mutual.Whole.Inputs.pinned?`. It checks
the primitive step and recovers the selected source equations from
the defining policy. At line 38 `Reading.operand` locates each of
the three premises and six head arguments in the original declaration.
The request for `eval` stays on that declaration. The
[contract][outspec] also requires that the name be vacant.

Use `Out10.Written.withOrdinary p` for an importing development.
The reduction policy cannot authorize recursive definitions, and
the nominal policy always publishes scheme keys. At declarations
without those keys, `Written.selector` enables the existing
ordinary recursion checks. This lets the [test checkpoint](lem-positive-tests.md)
require all five Out10 jobs and all 17 original imports. The
mathematical histories cover 2,583 jobs for HOL4 and 2,537 for
Isabelle/HOL. Both keep the selector refutation.

`Reading.facts_eq` identifies finite derivations from these original
trees with those of the witness batch in any preceding model with
standard data and list operations. Other imported values may vary.
`Reading.specification_iff` proves that the existing witness contract
already implements this least predicate, including the checked
operations at a common witness encoding. `Reading.no_selector`
proves impossibility for the original trees at the designated
interpretation of the completed link. No arbitrary value is supplied.

[`Written.scheduled`][outschedule] recovers both readings from the
issued jobs alone. The public substitution table uniquely solves the
source equations. The reduction and witnesses refer to the same
preceding functions. `Written.at_inputs` transfers both facts to any
target model solving the translated definitions and agreeing on the
initial signature and primitive batches. `Written.hol4` and
`Written.isabelle` exhibit such a model for each checked refutation.
They impose no truth condition on imported claims.

Run the [intact replay][outreplay] from the checkout root. An optional
last argument names a local Lem Git repository containing the pin.
The driver compares the projected syntax of all 18 files to the
reference parser, checks both printer diagnostics, requires both Whole
readings and exercises every witness, a later client and negative cases. It records source and
syntax hashes. It does not force full quantification or discharge
imported claims. The [kernel regression][outtests] checks a smaller
Boolean free-variable traversal and rejects a call on the parent.
It also audits the source and target theorems. The intact Out10 link
and reader decisions are executable observations.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Recursion.Examples.Out10.Targets +Silmaril.Logic.Lem.Recursion.Examples.Out10.Written.Tests +Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Split.Tests'
PYTHONPATH=tests/lem python3 -B -m recursion.out10
```

[out10]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/textests/out10.lem#L20-L65
[puremode]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L326-L356
[purechoose]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/convert_relations.ml#L1198-L1222
[outchecked]: ../../../Silmaril/Logic/Lem/Recursion/Examples/Out10/Checked.lean
[outexec]: ../../../Silmaril/Logic/Lem/Recursion/Examples/Out10/Execute.lean
[outadapter]: ../../../Silmaril/Logic/Lem/Recursion/Examples/Out10/Adapter.lean
[outrules]: ../../../Silmaril/Logic/Lem/Recursion/Examples/Out10/Defs.lean
[outthms]: ../../../Silmaril/Logic/Lem/Recursion/Examples/Out10/Thms.lean
[outcapture]: ../../../Silmaril/Logic/Lem/Recursion/Examples/Out10/Substitution.lean
[outtargets]: ../../../Silmaril/Logic/Lem/Recursion/Examples/Out10/Targets.lean
[outtests]: ../../../Silmaril/Logic/Lem/Recursion/Examples/Out10/Written/Tests.lean
[outbundle]: ../../../Silmaril/Logic/Lem/Recursion/Examples/Out10/Written/Read.lean
[outspec]: ../../../Silmaril/Logic/Lem/Recursion/Examples/Out10/Written/Defs.lean
[outschedule]: ../../../Silmaril/Logic/Lem/Recursion/Examples/Out10/Written/Thms.lean
[outreplay]: ../../../tests/lem/recursion/out10.py

### Class-constrained binary folds

[`Nominal.Binary.Written.bundle part cls`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Binary/Written/Read.lean)
reads this job in a larger policy. The callback needs the binary and
class components at the same type model. It checks the original
constructor layout, preceding inventory, newly recorded class scheme
and the exact saved body mapped along the actual extension.
The two lexical operations are separate children in the class
reconstruction profile. The match decomposes the input and applies
the candidate function to the two child trees in order.
`equation_iff` identifies that reading with both constructor equations.
`Reading.runtime` proves existence and uniqueness at every type
instance and dictionary. `Reading.valid` proves the saved equation for
any primitive-input policy. Uniqueness of the source solution at a
varying interpretation additionally needs standard data and lists
and the imported fold at the chosen nominal realization. The methods
can vary freely. `Classes2.written` checks an actual installation at
both selections. The intact replay requires the same callback.

The opt-in [`Nominal.Binary` adapter](../../../Silmaril/Logic/Lem/Recursion/Nominal/Binary/Adapter.lean)
links the original [`classes2.lem`][bintree]. Use `Binary.adapter p`
with a Standard plan or `Binary.extend p std base` with an existing
adapter and its Standard inclusion. Both preserve the class notes
needed by the later tree instance and the two product instances.
The default Standard policy is unchanged.

* [`Site`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Binary/Source.lean)
  requires one function, one parameter and an exhaustive match on that
  parameter. The first constructor holds the type parameter. The
  second holds two children of the same nominal type. Both calls must
  use their respective child binders in order. The registered schema,
  lexical constructor keys and published schemes must match. Neither
  operation may be captured by a pattern binder or the function name.
* [`Signature` and `Methods`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Binary/Methods.lean)
  infer one constraint from the resolved leaf method or check the full
  previously declared class signature. Both operations use the ordinary
  class expression judgment in the same scope. The combiner may be an
  infix operator or an applied function. Result types must have
  unambiguous tuple grouping. The adapter accepts neither arbitrary
  recursive expressions nor additional constraints.
* [`Tree.descent`, `equations` and `unique`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Binary/Thms.lean)
  use the datatype realization. Both fields are children in
  `Nominal.child_wf`. The datatype fold constructs the unique solution
  for arbitrary leaf and combining operations. No termination directive
  or algebraic law of the combiner is required.
* [`Binary.check? inc cls b key`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Binary/Linked.lean)
  recovers the selected source job in the final link, rechecks the
  methods with the class notes preceding the definition and compares
  the entire saved body. `Linked.targets std` proves both equations
  using the registered datatype operators in the induced HOL and
  Isabelle models. One HOL4 model realizes all ground instances under
  library separation and injective naming.
* [`Linked.sum? std`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Binary/Sum.lean)
  additionally checks the leaf projection, the selected addition
  dictionary and the saved scalar primitive. Success proves the sum
  law for every supplied weight function and tree. The
  [scope tests](../../../Silmaril/Logic/Lem/Recursion/Nominal/Binary/Tests.lean)
  replace addition with the right projection. If selected before the
  fold, it changes the tree results and fails the sum check. If
  introduced after the fold, it changes only the later product results
  and the original sum certificate is still recoverable.

The [kernel fixture](../../../Silmaril/Logic/Lem/Recursion/Nominal/Binary/Classes2/Thms.lean)
keeps the complete original root and reduces the imports to four
Num slices and a re-export. `Classes2.count_eq` identifies the resolved
function with `Count.compute` for every type assignment and dictionary.
[`Classes2.count_leaf`, `count_node` and `descent`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Binary/Classes2/Named.lean)
use the resolved `Leaf` and `Node` symbols in the same link. Change
the first recursive call to use the parent and the pinned compiler
still emits both scripts. The adapter refuses this change.
`Classes2.no_parent_solution` proves the resulting two equations have
no total solution when any leaf has positive weight.

The [separate executable replay](../../../tests/lem/recursion/classes2.py)
gets the 29-file closure from the pinned compiler, compares the syntax
trees, checks the sum law under the [shared supplements](../../../tests/lem/standard/Supplements.lean)
and appends a client. HOL4 and Isabelle selections and compiled OCaml
return `[2, 15, 2, 15, 10, 9]` for two direct calls, two tree instances
and the two product instances. The replay does not kernel-reduce the
entire library or run either prover. The pinned HOL4 auxiliary script
uses `cheat` to discharge termination. Isabelle emits
`termination to_num_bintree by lexicographic_order`. Neither script
supplies the Lean descent proof.

```sh
B=Silmaril.Logic.Lem.Recursion.Nominal.Binary
make check CHECK_TARGETS="+$B.Classes2.Named +$B.Tests"
PYTHONPATH=tests/lem python3 -B -m recursion.classes2
```

### Recursive predicates under a linked traversal

[Cmm's `apply_tree`][cpp] has a predicate leaf and a node containing
a list of labeled subtrees. It forwards the same execution to every
child. Import [`Recursion.Nominal.Traversal.Targets`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Traversal/Targets.lean)
for the following opt-in component. All names below are relative to
`Recursion.Nominal.Traversal`.

* `adapter p` extends a Standard plan. `extend p std base` layers the
  same hook over a larger policy with Standard component `std`. For
  HOL4 this can include the [Cmm set printers](lem-directives.md#cmm-set-operations).
* [`Site` and `Visits`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Traversal/Source.lean)
  require both original arms, no capture, the right argument positions
  and lexical resolution of the traversal in the node arm. The installer
  compares the entire ordered family and both preceding constructor
  schemes. The label and predicate domain come from the allocated fields.
  [`Layout.grouping_of_leaf`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Traversal/Adapter.lean)
  shows that a frozen `(X → bool) → tree` key on the lexical leaf
  gives exactly `tree → X → bool` in the publication. This preserves
  tuple boundaries inside `X`. It never infers an ambiguous grouping
  from the erased product.
* [`All.check?`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Traversal/All/Thms.lean)
  checks the saved [`List.all`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L395-L401)
  against the certified left fold. With the selected Bool printers the
  accumulator update uses the intrinsic conditional. For an unexpanded
  conjunction the checker verifies its identity and exhausts all four
  Boolean inputs. The resulting polymorphic law
  proves `All.local_on`. For arbitrary regular groups, `member`,
  `member_snd` and `All.mapChildren` handle recursive positions in lists.
* [`check? inc b key`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Traversal/Linked.lean)
  uses the traversal component, completed development and canonical
  public key. It retrieves an original active installation, checks the
  saved fold and resolves both symbols again. `Exports.equations` uses
  that very traversal on the original pairs. `Exports.node_of_smaller`
  allows any callback agreeing on strict children. `Exports.node_true`
  gives the universal test on members and `Exports.unique` identifies
  the only solution. `Exports.after` preserves the equations through
  subsequent checked extensions.

`Linked.targets` uses the Standard datatype and projection interpretations
for both closed equations. It gives satisfaction in the induced HOL and
Isabelle families and simultaneous ground realization for a separated
HOL4 library with injective naming. Termination comes from the datatype
fold. The Coq-only shallow length measure plays no role. The pinned HOL4
printer saves a `Hol_defn` using `EVERY`. Its auxiliary termination
script contains `cheat`. Isabelle prints a domain-qualified `function`
with bounded universal quantification and proposes `lexicographic_order`
on the focused slice. The Lean proofs use neither script and do not
discharge native prover obligations.

The [kernel example](../../../Silmaril/Logic/Lem/Recursion/Nominal/Traversal/Examples.lean)
retains [Cmm lines 174–298](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L174-L298)
including the original carrier declarations, execution records, aliases
and recursive source, with reduced imports. The [clients and controls](../../../Silmaril/Logic/Lem/Recursion/Nominal/Traversal/Tests.lean)
run the imported predicate at two flat triples, reject the nested pair
and check the plain and paired [OCaml Light callbacks](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L447-L457).
The installer covers one unsigned monomorphic, two-argument predicate
with the two ordered constructors above. Installing all OCaml Light
clauses or allowing arbitrary higher-order calls requires further rules.

```sh
T=Silmaril.Logic.Lem.Recursion.Nominal.Traversal
make check CHECK_TARGETS="+$T.Examples +$T.Tests"
lake env leanchecker --fresh "$T.Examples"
```

### Unsigned, interleaved function clauses

The [four recursive declarations in Pats3][clauses-src] introduce five
functions. The last group puts an independent definition between two
clauses of a recursive function.

```ocaml
let rec test44 [] = 0
    and test45 x = x + (2:nat)
    and test44 (x :: xs) = test45 x + test44 xs
```

Import [`Recursion.Clauses.Adapter`][clauses-api]. For a prepared
Standard profile `p`, `Clauses.adapter p` adds this fragment with
strict coverage. Use `Clauses.extend p std base` to extend a larger
adapter, with `std` the inclusion of Standard in its policy. The
ordinary planner publishes the distinct names. The installer checks
the complete original sequence. It adds only ordinary definitions.

* A single function may have several parameters. It must elaborate
  with its own name in scope to the weakening of a closed term.
* A group here consists of one unary list function with exactly one
  empty and one cons clause, and one independent function. The two
  cons fields must be distinct variables. All six orders are supported.
  `Rows.first_eq` proves which original binding is selected on each input.
* Inference shares one type per name and requires a closed solution
  of the joint constraints and unambiguous tuple grouping. The original
  expressions must check at those types in the active scope. The
  installer checks independence by inverting weakening, substitutes
  the independent definition and requires `Spine.Compiled` for the
  remaining recursion. Calls back from the peer, undetermined numeral
  types and recursion on a reconstructed input are outside this fragment.

[`Group.implements`][clauses-laws] proves uniqueness and existence for
the simultaneous equations on the open rows under standard Core data
and list operations. The imported functions can otherwise vary.
`Group.portable` follows both public names through later declarations.
It needs an admitted final interpretation with the same standard
operations. `Group.targets_iff` compares all three equations using the
final symbols under the standard list interpretation. As in
`ClosedTargets`, the HOL4 model construction requires a separated
library and an injective link. The Isabelle/HOL judgments use the
induced frames.

[The literal example][clauses-test] uses reduced Num imports.
`Pats3.joint` proves the three target comparisons together, and
`Pats3.fold_eq` identifies the shifted sum for every list. For larger
imports, [`Sum.check?`][clauses-sum] compares the actual saved bodies,
including their instantiated methods, with the arithmetic interpretation.
Its evidence yields `Sum.Correct.targets`. The negative controls change
the method or offset while keeping the types.

The preceding `test42` has no empty-list row. Strict linking rejects
it. The independent `p.parameterOver` policy selects a point on a miss,
here zero. The emitted OCaml raises `Match_failure` on that input
when the three single definitions are compiled separately. OCaml
rejects the emitted group for binding `test44` twice. The HOL4 and
Isabelle printers defer termination for this group. The Lean proofs
use structural descent independently of the auxiliary scripts.

#### Reading the original clause bodies

[Clauses.Written.bundle][clauses-written] takes the prepared profile,
Standard component and hooks of the containing policy. It has no
permission for a parameter miss by default. Pass
`Pattern.Source.Completion.parameter part.rules` for a component
`part` of the parameter policy. Only patterns in the issuing file
can use the extra permission. The reader rechecks the full lambdas
and both list rows in the predecessor, verifies the publication and
compares each saved definition after embedding the old symbols. It
then peels only the formal parameters and result annotation. The
operand plan retains the resulting typed trees in declaration order,
including the independent definition at its actual position.
`Single.meets` and `Three.meets` preserve the local rule conditions
of the projected trees.

[Single.unique and Three.unique][clauses-written-laws] compare the
denotations of these source trees under candidate assignments with
the installed definitions. They require the standard data and list
operations and a realization of the local expression rules.
`designated` supplies these hypotheses at the reference inputs.
`Single.valid` and `Three.valid` apply to any primitive input policy.
The saved bodies recompute at changed imports. The source equations
and the three comparisons for a group require the hypotheses above.
With a permitted miss the equation is for the selected completion.

The kernel checks the three single declarations with and without
the permission and a strict Boolean group with cons first. The
executable checks include the literal arithmetic group in all six
orders and a changed dictionary. The unchanged root with 28 imports
gave six operand readings across four jobs on both selections. Only
`test42` declined when the reader withheld permission. This last
observation and the arithmetic group's reader acceptance use compiled
evaluation. The all-input arithmetic laws above have kernel proofs.

```sh
n=Silmaril.Logic.Lem.Recursion.Clauses
make check CHECK_TARGETS="+$n.Examples +$n.Tests +$n.Written.Tests"
```

[clauses-src]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats3.lem#L226-L232
[clauses-api]: ../../../Silmaril/Logic/Lem/Recursion/Clauses/Adapter.lean
[clauses-laws]: ../../../Silmaril/Logic/Lem/Recursion/Clauses/Thms.lean
[clauses-test]: ../../../Silmaril/Logic/Lem/Recursion/Clauses/Examples.lean
[clauses-written]: ../../../Silmaril/Logic/Lem/Recursion/Clauses/Written/Read.lean
[clauses-written-laws]: ../../../Silmaril/Logic/Lem/Recursion/Clauses/Written/Thms.lean
[clauses-sum]: ../../../Silmaril/Logic/Lem/Recursion/Clauses/Linked.lean

## What the linker supplies

[Source syntax](lem-surface.md) retains the targets and ordered bindings in
`Surface.ValueDef.recursive`. The input to the [recursion API][defs] is a
resolved, typed `Group F S`.

- `Signature n k` assigns an argument and a result type to each of `k`
  distinct members. Parameters are shared within a group. A call uses the
  current parameter assignment. Products can package several arguments.
  Results and arguments can differ between members.
- `Rules.plain` binds the whole argument. `Rules.nat` binds nothing at zero
  and the predecessor at successor. `Rules.list` binds nothing at nil and
  binds the tail at index zero and the head at index one at cons. These forms
  guarantee coverage and disjointness. `Rules.clauses` enumerates the static
  patterns and bodies. `pattern_select`, `select_mem` and `select_pattern`
  prove the correspondence between inputs and clause environments.
- `Body.ret`, `branch` and `call` use Core terms over **only** the old
  fragment `F`. A call evaluates its argument, demands an answer, and binds
  it at index zero in the continuation. Subsequent calls and tests may use
  that answer. `Body.tail` forwards it unchanged. A branch demands only its
  selected arm. The normal form records demand explicitly, even for a call
  whose continuation discards the answer.

A linker must justify identity, scope, type instantiation, pattern compilation,
and which calls each path demands. Hoisting a call out of a branch can change
the domain. Group members cannot escape as first-class values inside a body.
Polymorphic recursion, general overlapping or incomplete patterns, and
recursive predicates are outside this syntax. Old globals have Core's total
semantics, under a fixed interpretation of nominal types.

### Recovering calls from a Core term

Import [`Recursion.Reify.Thms`][reify] for `reify`. It accepts a typed
term over `F.sum S.fragment` and returns a body with a derivation of
the [independent relation `Reifies`][reifydefs], or `none`.
The accepted forms are an ordinary term over `F`, a saturated group call
and a local let whose bound expression is such a call. The let body may
use its result and make more calls. Every call uses the current type
parameters. Recursive references under arbitrary applications or lambdas,
including in conditional arms, fail this check. There is no rewriting that
could move a call from an arm to the enclosing context.

`Reifies.eval` identifies the original term's value with the body's
one-step evaluation **for every candidate table**, including tables that
violate the equations. `Reifies.eval_lower` compares it with the generated
Core term. These guarantees precede and are independent of termination
checking. The [tests][reifytests] include a recognized non-decreasing call
and rejection of a changed type instance.

## Partial and total interpretations

For old model `M` and type assignment `δ`, a key is a member paired with a
typed input. `Group.step` runs one body using an arbitrary table of answers.
The same syntax runs in `Option` for bounded execution, `Part` for partial
functions, and `Id` for a total table.

[Partial semantics][partial] uses [Kleene recursion][kleene] and the
[continuous indexed result graph][results]. Continuity of the step is proved
by induction on the body, using continuity of partial bind. It requires no
continuity law for old primitives. They operate on defined values.

| Evidence | Guarantee |
| --- | --- |
| Any linked group | `unfold_denote` and `denote_le` characterize the least partial fixed point. `mem_denote_iff` says a result belongs to it exactly when some finite call depth returns that value. |
| `Group.Completes` and domain membership for the input | `Completes.guarded` and `equation_of_dom` justify the equation at that input. `complete` preserves defined values with any fallback elsewhere. |
| `Group.Total` | `solution` extracts the defined results. `Total.solves_iff` characterizes this table uniquely by the simultaneous equations. |
| A well-founded relation and `Group.Decreases` | `total_of_decreases` proves totality and [`evalWF`][wf] executes the calls directly. Each call on the selected path must decrease from the original caller, for every possible earlier call result. |
| `Group.structural = true` | `structural_total` works for every old model and type assignment. `evalStructural` computes the exact answer with a proved depth bound. |
| [`Group.IsTail`][tail] | A fallback shared by result type yields a total solution. This gives neither a termination proof nor uniqueness. |

The [checker][check] marks just the predecessor or list tail. It checks
both branches and shifts the marks when a call introduces a binder. Only a
marked variable can be a call argument. This admits mutual calls and several
calls on the same subterm. A decrease in a natural rank bounds **stack depth**,
so each sibling gets the same remaining fuel. A failed check or an exhausted
budget alone says nothing about divergence.

For a general well-founded order, `Body.runOn` passes evidence of decrease
to the recursive continuation at every call. `evalWF` uses Lean's
`WellFounded.fix` without deciding the order or searching for fuel.
[`evalWF_eq`][wfthms] proves agreement with the least partial semantics.

## Lowering and consequence

[Lowering][lower] uses fresh scheme-indexed symbols in `F.sum S.fragment`.
A separate interpreted copy of Core's scalar and list primitives fixes the
meaning of generated tests and patterns. Recursive calls lower to application
and a local let. `Clause.equation` returns a `HOL.Checked` equality with both
sides in the same context.

- `Group.valid_iff` identifies validity of every emitted equality in the
  induced HOL models with the shallow unfolding law at every type assignment.
  It quantifies over all HOL environments, including the pattern variables.
- Given `∀ δ, g.Total M δ`, `extend_valid` constructs a validating extension
  over `M`. `reduct_extend` recovers `M` and `extend_unique` proves uniqueness.
  [`checkedExtend`][checked] is executable for a structurally admitted group
  and equals this extension. [`extendWF`][wfthms] gives the same guarantee
  from a well-founded order and decrease evidence at each type assignment.
- `Group.entails_iff` preserves and reflects Core consequence on old sentences
  when the group terminates in every interpretation of the old premises.
  Both the type model and the old term model may vary.

### Equations in the target institutions

Import [`Recursion.Targets.Thms`][targets] to use the existing
[HOL4](logic-hol4.md) and [Isabelle/HOL](lem-isabelle.md) translations.
`Group.core_equation_iff` relates equality of the two Core values to one
shallow unfolding. Neither target uses a user-defined equality comparator.

- `hol4Equations` universally closes each equality and takes all ground
  type instances. A `FromLem.Link` checks scheme coverage and qualified
  lookup for the old, recursive and generated symbols. Given `g.Valid M`,
  `Valid.hol4_sat` works in standard target models that agree with the
  extended table and generated builtins. `hol4_realize` **constructs** such
  a model when type operator names are separated and the symbol names are
  injective. `hol4_reflect` uses fresh type operators for the conclusion.
- `isabelleEquations` allocates both sides in a common finite signature,
  wraps HOL equality in `Trueprop` and closes the local variables in Pure.
  `isabelle_iff` characterizes validity exactly in the coherent specialization
  of the extended table with the generated builtins fixed. `Valid.isabelle_at`
  also works in a larger shared frame, for use with `holds_of_derives`.

The two `Valid.*_reflect` theorems transfer target consequence from the
equations and translated premises to truth in the chosen interpretation,
provided it satisfies the source premises. The [examples][targetexamples]
obtain validity from termination certificates and rule out an Isabelle
interpretation of the growing loop over the specified scalar model.
These results concern the embedded logics. They do not certify an external
name table, termination tactic, printer or prover kernel.

### Checking an independent implementation

For a single function, leave the recursive argument bound in a Core
operator `s : a → a` over the preceding signature. A candidate `x`
in the target must satisfy the object equality `x = s x`. This tests
even higher-order results on their entire domain. The translation
needs no assumption that a recursive target slot already agrees.

* [`Native.Determines`](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/Defs.lean)
  says the source operator has exactly one solution at a specified
  interpretation and type assignment. [`Signed.Origin.determines` and
  `Ranked.Origin.determines`](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/Source.lean)
  identify that solution with the named runtime export after a checked
  continuation. The signed case uses the complete checked body. The
  ranked case binds the original guard, result, next key and update
  under the standard conditional.
* [`hol4_iff`, `hol_iff` and `isabelle_iff`](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/Thms.lean)
  characterize equation satisfaction in a given model. HOL4 requires
  standard type operators and agreement for the instances used by
  the operator, including inline replacements. HOL and Isabelle
  require a representation of the operator's allocated slots, possibly
  on different carriers. Their sequent checks every valuation of free
  variables. For Isabelle the model must satisfy the HOL schemas.
* [`hol4Select` and `select`](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/Choice.lean)
  construct the deep term `εx. x = s x`. Existence makes choice satisfy
  the equation and uniqueness fixes its value. The
  [ground compiler](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/Ground.lean)
  produces a fresh conservative HOL4 definition for each specialization
  and a valid Isabelle judgment. These are mathematical witnesses.
  Choice supplies no executable recursion algorithm or certificate
  for a native printer.

On changed imports, [establish uniqueness again](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/Unfolding.lean).
Signed validation compares one unfolding for every recursive candidate.
For a tail call it suffices to prove totality at the assignment in use.
The [decimal criterion](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/Values.lean)
derives termination from the four local laws above. It needs an output
equivalence but allows non-injective input and accumulator maps.
The [power criteria](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/Powers.lean)
relate a different base carrier to the named exports by preservation
of one, multiplication and the selected division, including at zero.
These are per-model results. They imply no coverage of extra theory
axioms or of all assignments from one ground instance.

The [decimal example](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/Examples.lean)
factors the arithmetic into three concrete methods. The generated
HOL4 constant agrees with both helper names from the scalar source
examples. A candidate returning the suffix unconditionally violates
the equation. Build the example and signed criteria with

```sh
lake build --wfail +Silmaril.Logic.Lem.Recursion.Targets.Native.Examples \
  +Silmaril.Logic.Lem.Recursion.Targets.Native.Powers
```

### One equation for a polymorphic nat match

Import [Native.NatMatch.Source](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/NatMatch/Source.lean).
Given a `Standard.Linked` development, `NatMatch.standard` takes
membership of a singleton recursive installation in
`development.files.jobs` and its pending one-parameter scheme.
For any of the [three admitted shapes](#literal-and-offset-matches-on-a-polymorphic-functions-nat-argument)
it recovers the active source occurrence, the checked rows and a
qualified symbol in the final runtime. The scheme excludes the
monomorphic rules and those requiring a list input. `NativeAt.map`
preserves the result through further file installations.
`NativeAt.shallow` identifies a `Shallow.Value` with the same canonical
key. For other policies, `NatMatch.installed` additionally needs
`Source.Governed` for the declaration, covering direct rules and
rules with expression premises.

The [operator](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/NatMatch/Defs.lean)
tests the literal rows in order. At an offset row it binds the
remainder and passes the original argument to the checked body.
It uses the preceding signature and the library's pattern primitives.
It binds the proposed recursive function locally. With standard data
and pattern operations,
[`Arms.fixed_iff`](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/NatMatch/Thms.lean)
proves that one fixed-point equation is equivalent to **all** the
row equations at that assignment. A validating program then supplies
uniqueness. The independent model criteria above check the instances
used by this operator, including the literal tests and subtraction.

The [binary power example](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/NatMatch/Examples.lean)
recovers the operator from the original `Num.gen_pow_aux` and the
small prelude of the named power example. For both selections,
`Examples.Power.native` gives an Isabelle judgment and a conservative
ground HOL4 witness for each assignment. The implementation agrees
on **all** binary operations, including non-associative ones.

* After revalidating the rows, `Examples.Power.agrees_iff` gives an
  exact test for retaining the named function. On a carrier with at
  least two elements the predicate must agree with evenness at every
  exponent from two onward. On a singleton carrier the predicate is
  unobservable. Necessity uses an operation that swaps two elements
  of the carrier and ignores its right operand. A single fixed
  multiplication might fail to distinguish the predicates.
* For [different representations](../../../Silmaril/Logic/Lem/Recursion/Targets/Native/NatMatch/Power.lean),
  `square_related` only needs agreement of the predicates from two
  onward, related inputs and preservation of the relation by the two
  operations. It makes no coverage claim for unrelated elements.

```sh
lake build --wfail +Silmaril.Logic.Lem.Recursion.Targets.Native.NatMatch.Examples
```

## What the Lem backends request

The [Lem Manual §§6.2.4–6.2.5][manual] describes mutually recursive clauses
and deferred termination proofs. At Lem revision
`3802cb04b53d5f1096a464e51ecbfb2a750a7ccd`,
[`try_termination_proof`][setting] requires every distinct member of a
genuinely recursive group to request `automatic` for that target. The
directive itself carries no proof.

| Backend | Automatic | Deferred |
| --- | --- | --- |
| [HOL4][hol] | `Define` | `Hol_defn` or `Defn.Hol_multi_defns`, then `Defn.save_defn` with automatic computation import disabled. [HOL4's definition package][defn] distinguishes primitive definitions from definitions with termination conditions. The [auxiliary template][auxhol] contains `cheat` and must never serve as a certificate. |
| [Isabelle/HOL][isa] | `fun` | `function (sequential,domintros)` and a pattern completeness proof. The [function package][functions] provides domain-conditional partial equations before termination. The [auxiliary script][auxisa] tries `lexicographic_order`. |

The [HOL4 printer input][clausenames] contains one name per clause, including
repetitions. A deferred definition with three clauses for a single function,
such as Ackermann below, also takes the `Hol_multi_defns` path.

Lem can [insert undefined values during pattern compilation][patterns].
The printer maps [`L_undefined`][undef] to [`ARB`][arb] or
[`undefined`][isaundef]. The separate `failwith` operation is [defined by
`ARB` in HOL4][holfail] and [declared with code abort in Isabelle][isafail].
These are total logical values. They neither represent an empty partial graph
nor justify arbitrary recursive equations. This development leaves old
underspecified symbols to the model and makes no identification of a Core
carrier's point with either backend's chosen value.

## Examples and replay

The [examples][examples] compare mutual parity with `Nat.bodd`, annotate a
polymorphic list with suffix lengths using two result types, and identify nested
lexicographic recursion with Mathlib's `ack`. Both loop examples return zero
at zero and have no result at any positive input. Forwarding the self-call
admits distinct total interpretations. Applying successor to it makes every
total expansion of the given scalar model impossible.

`Ackermann.compute` evaluates a fresh Core global in the model constructed
by `extendWF` using a lexicographic order on pairs of naturals. Its linked
body uses explicit zero tests and predecessors for the following Lem clauses.

```text
open import Pervasives
val ack : (nat * nat) -> nat
let rec ack (0, n) = n + 1
    and ack (m + 1, 0) = ack (m, 1)
    and ack (m + 1, n + 1) = ack (m, ack (m + 1, n))
```

```lean
import Silmaril.Logic.Lem.Recursion.Examples
open Silmaril.Logic.Lem.Recursion.Examples

#eval Ackermann.compute (2, 4)  -- 11
example (m n : Nat) : Ackermann.compute (m, n) = ack m n :=
  Ackermann.compute_eq m n
```

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Recursion.Targets.Examples +Silmaril.Logic.Lem.Recursion.Nominal.Count.Tests'
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Recursion.Unfold.Examples'
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare.Thms +Silmaril.Logic.Lem.Recursion.Spine.Ordered.Compare.Tests'
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Thms +Silmaril.Logic.Lem.Recursion.Spine.Ordered.Qualified.Lists.Tests'
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Recursion.Spine.Partition.Thms +Silmaril.Logic.Lem.Library.Structural.Tests'
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Recursion.Source.Standard +Silmaril.Logic.Lem.Recursion.Source.StandardTests +Silmaril.Logic.Lem.Recursion.Spine.Ordered.Tests +Silmaril.Logic.Lem.Recursion.Spine.Ordered.Zip.Thms +Silmaril.Logic.Lem.Recursion.Spine.Ordered.ListExtra.Thms'
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Recursion.Spine.Tests +Silmaril.Logic.Lem.Recursion.Reify.Tests +Silmaril.Logic.Lem.Recursion.Source +Silmaril.Logic.Lem.Recursion.Source.Tests +Silmaril.Logic.Lem.Recursion.Source.Targets.Examples'
```

To inspect the upstream output, build `bin/lem` at the revision above
([prerequisites](logic-hol4.md#replaying-the-backend-example)). Set
`LEM` to that checkout and run in an empty directory. This parity example
uses the usual alternating calls. The manual's displayed example additionally
negates the recursive answers.

```sh
export LEMLIB="$LEM/library"
cat > parity.lem <<'LEM'
open import Pervasives
let rec is_even (0:nat) = true
    and is_odd 0 = false
    and is_even (n + 1) = is_odd n
    and is_odd (n + 1) = is_even n
LEM
for mode in deferred one both; do
  mkdir "$mode"
  cp parity.lem "$mode/"
  (cd "$mode" && "$LEM/bin/lem" -hol -isa parity.lem)
  case "$mode" in
    deferred) echo 'declare {hol; isabelle} termination_argument is_even = automatic' >> parity.lem ;;
    one) echo 'declare {hol; isabelle} termination_argument is_odd = automatic' >> parity.lem ;;
  esac
done
```

The first two runs emit deferred definitions. Only the third selects
`Define` and `fun`. The source in `deferred/parity.lem` has SHA-256
`7b8c7f9db1092aa237d9f859030ba9f95dbc9fa94964542bc9a68a8f1c3cd172`.
This replay inspects generated scripts without running either prover.

[api]: ../../../Silmaril/Logic/Lem/Recursion.lean
[defs]: ../../../Silmaril/Logic/Lem/Recursion/Defs.lean
[standardtargets]: ../../../Silmaril/Logic/Lem/Recursion/Source/Standard.lean
[standardtests]: ../../../Silmaril/Logic/Lem/Recursion/Source/StandardTests.lean
[admission]: ../../../Silmaril/Logic/Lem/Development/Recursive/Source.lean
[steps]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Source.lean
[countmap]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L261-L280
[unzip]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L978-L983
[splitwhile]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L702-L716
[either]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/either.lem#L128-L145
[sumtype]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/either.lem#L13-L32
[sumpart]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L729-L739
[sumview]: ../../../Silmaril/Logic/Lem/Library/Structural/Views.lean
[partinput]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Partition/Input.lean
[partition]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Partition/Thms.lean
[local]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Local.lean
[gensource]: ../../../Silmaril/Logic/Lem/Recursion/NatMatch/Genlist/Defs.lean
[genproof]: ../../../Silmaril/Logic/Lem/Recursion/NatMatch/Genlist/Thms.lean
[gentests]: ../../../Silmaril/Logic/Lem/Recursion/NatMatch/Genlist/Tests.lean
[destsite]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L438-L457
[destdefs]: ../../../Silmaril/Logic/Lem/Recursion/Spine/DestInit/Defs.lean
[destproof]: ../../../Silmaril/Logic/Lem/Recursion/Spine/DestInit/Thms.lean
[desttests]: ../../../Silmaril/Logic/Lem/Recursion/Spine/DestInit/Tests.lean
[inferrec]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Infer.lean
[spinelower]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Elaborate.lean
[spinecheck]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Check.lean
[spinethms]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Thms.lean
[spineimpl]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Lowering.lean
[spinefold]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Fold.lean
[spinetests]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Tests.lean
[spinetargets]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Targets.lean
[listfold]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L317-L323
[listlib]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem
[exprcons]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1400-L1405
[source]: ../../../Silmaril/Logic/Lem/Recursion/Source.lean
[sourcecheck]: ../../../Silmaril/Logic/Lem/Recursion/Source/Check.lean
[sourcethms]: ../../../Silmaril/Logic/Lem/Recursion/Source/Thms.lean
[cases]: ../../../Silmaril/Logic/Lem/Recursion/Source/Match/Thms.lean
[demand]: ../../../Silmaril/Logic/Lem/Recursion/Demand/Thms.lean
[sourcetargets]: ../../../Silmaril/Logic/Lem/Recursion/Source/Targets/Thms.lean
[linkedtargets]: ../../../Silmaril/Logic/Lem/Recursion/Source/Targets/Examples.lean
[sourceexample]: ../../../Silmaril/Logic/Lem/Recursion/Source/Examples/Thms.lean
[hooks]: ../../../Silmaril/Logic/Lem/Recursion/Source/Hooks.lean
[sourcetests]: ../../../Silmaril/Logic/Lem/Recursion/Source/Tests.lean
[pnum]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1152-L1168
[ocamlpat]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/patterns.ml#L2055-L2090
[reify]: ../../../Silmaril/Logic/Lem/Recursion/Reify/Thms.lean
[reifydefs]: ../../../Silmaril/Logic/Lem/Recursion/Reify/Defs.lean
[reifytests]: ../../../Silmaril/Logic/Lem/Recursion/Reify/Tests.lean
[partial]: ../../../Silmaril/Logic/Lem/Recursion/Partial/Thms.lean
[kleene]: ../../../Silmaril/Semantics/Domain/Kleene.lean
[results]: ../../../Silmaril/Semantics/Domain/Parameterized/Indexed/Thms.lean
[ranked]: ../../../Silmaril/Logic/Lem/Recursion/Structural/Thms.lean
[check]: ../../../Silmaril/Logic/Lem/Recursion/Structural/Defs.lean
[nominal]: ../../../Silmaril/Logic/Lem/Recursion/Nominal/Thms.lean
[occurs]: ../../../Silmaril/Logic/Lem/Recursion/Nominal/Defs.lean
[family]: ../../../Silmaril/Logic/Lem/Datatype/Induction/Thms.lean
[cpp]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L282-L298
[bintree]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/classes2.lem#L18-L25
[countdef]: ../../../Silmaril/Logic/Lem/Recursion/Nominal/Count/Defs.lean
[count]: ../../../Silmaril/Logic/Lem/Recursion/Nominal/Count/Thms.lean
[counttest]: ../../../Silmaril/Logic/Lem/Recursion/Nominal/Count/Tests.lean
[wf]: ../../../Silmaril/Logic/Lem/Recursion/WellFounded/Defs.lean
[wfthms]: ../../../Silmaril/Logic/Lem/Recursion/WellFounded/Thms.lean
[tail]: ../../../Silmaril/Logic/Lem/Recursion/Tail/Thms.lean
[lower]: ../../../Silmaril/Logic/Lem/Recursion/Lowering/Thms.lean
[targets]: ../../../Silmaril/Logic/Lem/Recursion/Targets/Thms.lean
[targetexamples]: ../../../Silmaril/Logic/Lem/Recursion/Targets/Examples.lean
[checked]: ../../../Silmaril/Logic/Lem/Recursion/Thms.lean
[examples]: ../../../Silmaril/Logic/Lem/Recursion/Examples.lean
[manual]: https://www.cl.cam.ac.uk/~pes20/lem/built-doc/lem-manual.html#recursive-definitions
[setting]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typed_ast_syntax.ml#L1217-L1240
[clausenames]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L3351-L3367
[hol]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L1255-L1274
[isa]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L3815-L3827
[auxhol]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L3073-L3084
[auxisa]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L3035-L3049
[defn]: https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/tfl/src/Defn.sml#L1331-L1339
[functions]: https://isabelle.in.tum.de/library/Doc/Functions/Functions.html
[patterns]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/patterns.ml#L1592-L1599
[undef]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L1391
[arb]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L1183
[isaundef]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L950
[holfail]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/hol-lib/lemScript.sml#L62
[isafail]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/isabelle-lib/LemExtraDefs.thy#L67-L69
[comparisons]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L87-L156
[booland]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem#L35-L39
[matrix]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Terms.lean
[literalcomparison]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Compare/Thms.lean
[comparisonclient]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Compare/Tests.lean
[zip]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L959-L967
[zipsame]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list_extra.lem#L146-L156
[splitat]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L623-L647
[orderedcheck]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Check.lean
[ordereddefs]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Defs.lean
[orderedshape]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Shape.lean
[prefixsource]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L743-L751
[distinctsource]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L1001-L1009
[eqinline]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L55-L77
[qcheck]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Qualified/Check.lean
[qdefs]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Qualified/Defs.lean
[qinput]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Qualified/Lists/Input.lean
[qlists]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Qualified/Lists/Thms.lean
[orderedthms]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Thms.lean
[orderedtests]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Tests.lean
[extraeq]: ../../../Silmaril/Logic/Lem/Library/Lists/Extra/Thms.lean
[lastinit]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list_extra.lem#L58-L81
[reconstruct]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Reconstruct.lean
[literalzip]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/Zip/Thms.lean
[literalextra]: ../../../Silmaril/Logic/Lem/Recursion/Spine/Ordered/ListExtra/Thms.lean
