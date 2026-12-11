# Reading typed Lem source expressions

Import `Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms`. The reader
checks an existing, typed Core term against an original Lem expression.
Use it when a saved body or a callback already supplies the type arguments
and the application structure. It does no inference of global instances.

For a complete Standard link start with [the combined reader](#standard-links).
For an individual expression the smaller API below works in any world.

## Ordinary expressions

In `Silmaril.Logic.Lem.Reconstruction.Expression`, call

```lean
Read.ordinary? w ns (ps := ps) ls Γ e t
```

Here `ps` names the type parameters, `ls` lists locals starting at index
zero, `Γ` gives their types, and `e` is a `Surface.ExprNode`. The returned
subtype contains a `Tree w.lookup ns ps (ordinary ps) ls Γ e a` and a proof
of `tree.emit noForms = t`. Keep the original outer span by pairing the
input expression with the tree in a `Located`. Use `Tree.typing`,
`Tree.ordinary_lowers` and `Tree.ordinary_eval` for the source judgment,
lowering and open value, respectively.

The reader covers each ordinary rule. It checks local shadowing, resolves
canonical names, and checks the scheme and symbol of the supplied reference.
The reference retains its entire type substitution. It peels application,
source grouping, ascription, infix syntax, simple curried binders and local
bindings. Conditionals, right-nested tuples and lists require the installed
heads at the exact types. A beta-equivalent replacement can fail this check.

The default path limit `Read.depth e` counts wrappers, implicit applications,
currying, nested constructors and annotations. Override it with `(fuel := k)`.
Failure is inconclusive. For instance, `World.symbolEq` may lack a comparison
for a symbol, a type annotation may require a specialized checker, or the
term may use an installed rewrite. There is no assumption that all symbols
are decidable, or that the search finds every derivation.

## Combining forms

A `Read.Proposer w code ok` examines a source site and its supplied term.
A successful proposal supplies a tag, ordered child sites with their terms,
an exact assembly equation, and the local side condition. Children can use
different contexts. Use `Read.argument?` and `Argument.assemble` to split
and rebuild an application. `Read.same?` compares erased syntax and recovers
typed equality, including hidden type arguments.

```lean
Read.read w ns (c.sum d) (p.sum q) (left.sum right).step k ls Γ e t
```

The reader tries ordinary rules first. It then recursively checks each
proposed child with the joint reader and a smaller budget. Either profile
can therefore occur under the other. A left proposal takes priority even
if its children fail. For overlapping forms use a custom `Read.Step` with
backtracking. Supply enough fuel for synthetic child syntax.

The result carries `.tree`, `.emits` and `.meets`. Its `.lowers` theorem
requires a `Licensed` rule for each profile. Its `.eval` theorem requires
the model to interpret the data and list operations and requires a
`Realizes` law for each profile at the chosen type assignment. The result
is equality of functions on local environments. Combine the local laws
with `Licensed.sum` and `Realizes.sum`. No semantics of a printer directive
or foreign implementation follows solely from syntactic equality.

## Checking a public definition

Import [`Read.Linked`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Linked.lean)
when a complete linked build supplies the terms.

```lean
Read.definition? b path sig code ok (fun ns => (proposals ns).step) fuel
Read.ordinaryDefinition? b path sig fuel
```

The first call takes a profile family indexed by the original namespace.
The second uses ordinary rules only. Both resolve `path` at `sig.scheme`,
retrieve the saved body using the canonical key, then search the original
definition jobs for that key. The RHS retains its span and uses the
visibility of its own declaration. An explicit signature must match
including parameter names. For an inferred signature the requested scheme
must match and the reader uses the caller's parameter names.

A returned `Read.Definition` includes the job membership, export, body
availability and `Read.Result` for exactly `value.saved available`. Its
`.denotes` theorem identifies the public value with the direct tree
interpretation at any type assignment satisfying the local model laws.
Compose it with `Shallow.Value.readHOL4_eq` or `readIsabelle_eq` for the
induced target interpretation. Private names, family specializations,
installation jobs and exports without saved bodies are outside this search.

The [alias example](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/LinkedTests.lean)
uses the [pinned composition operator](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function.lem#L38-L39)
from a linked excerpt and recovers its original file through an importing module.

## Patterns and vectors together

Import [`Read.Mixed.Thms`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Mixed/Thms.lean).
For `d : Standard.Linked target sources` call

```lean
Read.Mixed.public? (Read.Mixed.standard d) path sig
```

For another combined policy, supply `Mixed.Inputs` with the linked
numeric operations, pattern profile, resolver imports, rule inclusion
and hooks. `proposer` is also usable at open sites or in a larger sum.
Pattern arms use the full `Hooks.runGroup` chain to suggest terms. Each
suggestion must reconstruct the exact parent and pass the joint reader
on all its children. This includes shadowed arms. The two local
interpretations are transported to the build's carriers by proved type
model equalities.

For a match such as `match (Left true) with Left x -> x | Right y -> not y end`,
the scrutinee alone leaves the type of the right payload open.
If that check fails, `Mixed.patternInput` asks
[`Pattern.Linker.withInput`](../../../Silmaril/Logic/Lem/Pattern/Linker/Expression/Check.lean)
for the typed scrutinee using the original rows and expected result.
The pattern reader still checks coverage, arm order and exact code,
and the joint reader checks each child.

For a returned certificate `u`, `Mixed.lowers u` proves lowering at the
job's namespace. `Mixed.denotes u δ` proves that the public value equals
`Mixed.denote u δ` at every type assignment. The latter interprets
pattern bindings by the least matching row and vectors by their direct
positions. The pattern and vector model laws follow from the installed
imports. `Mixed.hol4` and `Mixed.isabelle` give the same equality for
both induced readings of **that build**. These results do not assert
agreement between independently selected primitive models or external
printer output.

The [mixed test](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Mixed/Tests.lean)
links two complete files, supplied in reverse dependency order. One uses a
polymorphic tuple pattern around a vector. The importing file has a match
inside a vector. Under the two component policies, kernel conversion
constructs both certificates for both target selections. The producer
returns the second component for every type, and the client is the
Boolean identity under both induced target readings. Separate executable
checks use the full Standard policy and reject either single-profile
reader and insufficient depth.

The [pattern](lem-patterns.md) and [vector](lem-numeric.md) profiles
determine the boundary. Matches and parameters require a covered matrix.
A [local let](lem-patterns.md#reading-successful-local-lets) can instead
prove a hit on a literal list or, with a maker, a unary introduction.
Vector positions must be closed. A linked rewrite, an unsupported symbol
comparison or an additional form needs its own checked decomposition.

## Standard links

Import [`Read.Combined.Thms`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Thms.lean).
For a Standard link `d` use

```lean
Read.Combined.reader d ps ns fuel ls Γ e t
Read.Combined.public? d path sig
```

The first call checks an open term. The second retrieves a public
definition job and its saved term. After ordinary rules the reader
tries constrained references and grouped class applications, scalar
literals, marked inline uses, patterns, vectors, records and sugar. It obtains the class inventory from the final
world and the visibility from the original site. `Combined.proposer`
can itself be extended by `Proposer.sum`. The default fuel is 256.

`Combined.eval` proves equality on all local environments.
`Combined.lowers`, `denotes`, `hol4` and `isabelle` specialize the
public definition laws. They use the designated model, including the
actual factory selections, ordered pattern tests and positional vector
operations. The [composed reader test](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Tests.lean)
places a class call under a contracted inline, inside a case, inside a
vector. A smaller kernel example reads a constant function whose
operand disappears in Core. That operand must still have a source tree.

### Jobs and claims

For a particular `Job.definition k ns spec rhs` in the build, use
`Combined.job? d mem` with its membership proof. The result records
the signature, a public definition certificate and equality with that
very job. Without a `val` the linked symbol supplies the scheme.
Written type variables supply the rigid parameter names. If there
are none, the reader uses the linker's inferred names. A different
arity, a missing export or a missing saved term stops the check.

Import [`Read.Combined.Goals`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Goals.lean)
and use `Combined.goal? d q` for an obligation in
`d.development.obligations`. A shallow named goal supplies `q` in
`.claim`. The underlying call is

```lean
Combined.At.reader d.prepared (Combined.origin d q) q.body.params q.scope fuel
  q.body.locals q.body.ctx q.body.matrix q.body.checked.term
```

The term, namespace, dictionary inventory and preferred inline bodies
all come from the claim's original world. Later installations can
change which proposal succeeds. The clause hook retains the distinct
type arguments of nested quantified expressions and nullary
constructors. `ClaimBody.matrix_scope` accounts for the original
proposition and any binders removed by closure.

For a returned `u`, `Combined.Goal.eval u δ` identifies the open
evaluation with `Combined.Goal.value u δ`. The equivalences
`holds_iff`, `hol4_iff` and `isabelle_iff` quantify over **all**
assignments and local values, including dictionary inputs. The latter
two use the target models induced by this one link.
`target_iff` works for any institution comorphism whose model reduct
is the designated runtime. For candidate lexical models see
[the combined operation laws](#when-earlier-interpretations-vary) and
[`Development.Target.goal_source_iff`](../../../Silmaril/Logic/Lem/Development/Targets/Equations/Source/Thms.lean)
with the required primitive and local form laws.

Reading a claim supplies its meaning. Its truth requires a separate
proof. The [kernel test](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/GoalTests.lean)
reads an open polymorphic theorem and a false assertion that use
the same inline function. A Boolean case split proves the theorem,
and the empty assignment refutes the assertion.

### Comparing two links

Import [`Read.Combined.Alignment`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Alignment.lean).
The following equivalences connect the
[typed Core comparisons](../../../Silmaril/Logic/Lem/CrossTarget/Compound/Check.lean)
to the direct meanings of two recovered source trees.

* `Under.agree_iff` applies at open sites with the same typed inputs
  and result, and with equal carrier tables. The expressions, names
  in scope, policies and primitive symbols can differ.
* `Goal.aligned_iff` needs equal final carrier tables. Alignment of
  the linked sentences is equivalent to equality of their telescopes
  and equality of the **whole functions** `Goal.value u` and
  `Goal.value v`. The telescope retains the parameter count and
  every local type, including unused or implicit arguments.
* `registered_iff_denote` characterizes the existence of a
  `Compound.Registered` symbol pair for two public definitions at
  the same canonical key and signature. Given such a pair, use
  `publicPair? d f pair sig fuel` to recover both located definitions
  and a proof of equality of their meanings.
  `registered_iff_targets` gives the characterization for the
  induced HOL4 reading of one body and the induced Isabelle/HOL
  reading of the other, for any HOL4 vocabulary and stem.

The function equalities use `HEq` because their types refer to
different worlds. The goal proof transports evaluation through each
claim's extension and uses both trees in their original lexical
scopes. The comparisons are semantic. To assert that both selections
refer to the same written claim, also identify the occurrences.

In the [kernel test](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/AlignmentTests.lean)
the two selections name a polymorphic function's parameter differently.
They agree on the function and on a matrix that applies it. A second
matrix applies the identity on HOL4 and negation on Isabelle. Both
universal closures fail, but on a constant-false predicate the matrices
return different Booleans. The test proves the two tree functions unequal.

### Whole developments

Import [`Read.Combined.Guarded`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Guarded.lean)
to use the combined expressions with the
[`Whole.ReaderAt` traversal](../../../Silmaril/Logic/Lem/Reconstruction/Whole/Read.lean).
For a Standard link `d` and a checked installation reader `install`,
write

```lean
let R := Read.Combined.Guarded.reader d.prepared install 96
R.files? d.development.files rfl rfl
```

Each expression uses the exact term, parameters and world in the
issued code. Each extended form retains the policy, the Standard
component and the two equalities identifying the policy and carrier
table in that world.
`R.covers d.development rfl rfl success` converts success to a
matching tree for the entire batch. This requires an installation
contract, including its law, for **every** selected installation.
To combine several contracts start with `Guarded.expressions p`,
which declines every installation, and use `R.union next`.

Import [`Read.Combined.GuardedTargets`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/GuardedTargets.lean)
for the semantic consequences. `Whole.goals_eq` identifies the
projected claims in link order. For any such tree `x`,
`Guarded.targets d.development x` identifies entailment of its
translation in each adapted target room with universal truth of the
original tree under `Guarded.goalMeaning x`. Both rooms pin the
imports and installed primitives to the link's designated runtime.
No assumption that the claim is true is needed.

The [batch test](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/GuardedTests.lean)
checks coverage by kernel conversion for both selections. Removing
the datatype reader or removing the pattern profile makes the check
fail. A separate executable example puts a vector in a nominal
match and observes two assertions with different truth values.

### Supplemental policies

For a development `b : Elaboration.DevelopmentWith r p.types fs`
and `inc : Elaboration.Component p.rules r p.types`, use

```lean
let R := Read.Combined.Guarded.readerWith p inc install 96 (hooks := hooks)
R.files? b.files rfl rfl
```

Here `install : Whole.InstallReaderAt L (some r) p.types` checks
installations authorized by **the active policy**. The result uses
the same `Guarded.alignment p L` and `Guarded.targets b x` as a
Standard link. To start with an empty installation contract, use
`Guarded.expressionsWith p inc 96`. Both accept an optional
`hooks : Elaboration.Hooks (some r) p.types`. The default is
`p.adapter r inc`.

For an open site use `Combined.Under.reader p inc ⟨w, hr, hd⟩ ps ns fuel`
with `hr : w.rules = some r` and `hd : w.types = p.types`. Its
`Under.licensed` and `Under.realizes` laws use projected class notes,
installed views and primitives. The supplied hooks can suggest terms
for operands that are missing from the Core expression. The reader
checks each operand against the original syntax and compares the
rebuilt term with the one the active policy issued. An unsupported
override can cause the reader to decline.

Component inclusion gives one direction of rule transport. A larger
policy can admit a different installation or give another hook
priority. Its installation reader needs evidence for the actual
publication and world extension. For nominal recursion, use
`Component.right (a := Recursion.Nominal.Mutual.Written.rules p.groups t want) (b := p.rules) rfl`
and the `.install` callback of
`(Recursion.Nominal.Mutual.Whole.reader p want).atTypes p.types`.
See the [composed policy example](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/SupplementalTests.lean).

### When earlier interpretations vary

Import [`Read.Combined.Models.Linked`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Models/Linked.lean).
The original syntax, type table, lexical symbols, dictionary selections and
ordered child scopes stay fixed. The earlier term table `M` can vary.
For an open guarded result `x` the application is

```lean
Guarded.eval_model h M x data lists ops δ
```

Here `h : w.types = D` and `M : @Core.Model D w.frag`. The two
ordinary reducts must be `Data.model` and `Lists.model`.
Supply `ops : x.tree.Meets (Guarded.code p w ns ps) (Guarded.laws p w ns ps h M)`.
The result identifies Core evaluation with `Tree.denote` using
`Guarded.meaningAt p w ns ps h M δ` at **every** local environment.
Source meanings take open child values. They do not evaluate the proposed
parent implementation.

The [local laws](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Models/Defs.lean)
apply only at visited tags.

| Form | Additional evidence |
| --- | --- |
| Separate or grouped class call | The existing reader evidence. Dictionary values and selected method implementations come from `M`. |
| Scalar or overloaded literal | The scalar primitive reduct. A selected numeral field is evaluated in `M`. |
| Inline reference or application | The preferred body equation at the referenced symbol's scheme. Application needs no equation. |
| Vector operation | The installed vector primitive reduct. |
| Datatype operation | Alignment of the published constructor or record layout. Splitting the spelling needs no equation. |
| Pattern or sugar | Preserved [source observations](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Models/Observations.lean) and a local `Models.recheck` witness. |

The last row uses the lexical pattern relations, including erased introductions,
and preserves the selected bind and any explicit miss at the used instances.
For a unary let the public spelling must still implement the injection.
`Models.fixed` suffices when the typed references of the step and each child
retain their runtime values. For changing inputs, `recheck` permits a
scheme-preserving renaming into the lexical runtime. The renamed references
must realize the candidate values at every type assignment. Renaming must
commute with this step's emission as **syntax**, and the renamed children
must meet its side condition. `Models.let_hits` proves that the actual
candidate initializer still hits. This sufficient test can exclude a changed
input with no representative in that runtime.

* `Guarded.holds_model_iff` and `target_model_iff` reduce the model along
  the claim's actual extension. They identify truth of this claim with the
  universally closed source reading. No truth premise is needed.
* `Guarded.qualified` for the Standard class reader and `Models.qualified`
  for the component class reader give both `qualifiedEquations` for an
  admitted final model. Reduce through the suffix and the installation.
  The fresh definition equation follows from admission. The local laws on
  the full RHS also justify the focused written operand.
* For a client taking `Realizes` on **all** ready tags, use
  `Guarded.realizes_ready` or `Models.realizes_ready` with the stronger
  implication from readiness to the operation laws. `runtime_laws`
  supplies that implication at the designated model. Component inclusion
  alone makes no such promise in a candidate model.

The [kernel regression](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Models/Tests.lean)
changes an import under an exhaustive match in one parsed claim. A single
import contract admits both choices. The test proves that the source value
changes on both selections. A preferred constant-true expansion
fails the local obligations when the import is identity.

### Consequence for selected claims

Use [`ToHOL.Shared.Whole.inputs_iff_of_local`](../../../Silmaril/Logic/Lem/ToHOL/Shared/Whole.lean)
for a whole certificate `u`, a set of premise readings `ps` and a conclusion
reading `q`. It projects consequence in the linked Core room to the
original source implication at each permitted input. All claims use the
same restored model, reduced along their individual claim maps.

For each `x ∈ insert q ps`, supply
[`x.val.LocallyRealized M μ`](../../../Silmaril/Logic/Lem/Reconstruction/Whole/Goals.lean)
in that lexical reduct. This keeps the data and list laws. At each type
assignment choose a condition that the tree meets and under which the
form handler realizes the corresponding step, including its open child
terms. The tree already passed the original reader checks.
`GoalTree.Realized.toLocal` chooses the reader's full condition.
For a guarded reading use `Guarded.locallyRealized x.val M h data lists ops`
with the carrier equality and visited operation laws above.

Given these proofs as `used`, the common projection is

```lean
have source := ToHOL.Shared.Whole.inputs_iff_of_local u P C μ ps q used
```

Take `jobs := ToHOL.Shared.Whole.job u`. Compose `source` with the
existing target equivalence for premises `jobs '' ps` and conclusion
`jobs q`, using `target.symm.trans source`. The [Isabelle schema](../../../Silmaril/Logic/Lem/ToIsabelle/Shared/Schema.lean)
uses `ToIsabelle.Shared.Schema.room_entails_iff inc P C`. The
[joint HOL4 room](../../../Silmaril/Logic/HOL4/FromLem/Shared/Thms.lean)
uses `HOL4.FromLem.Shared.entails_iff P C scope params sep inj`.
Their shared signature, separation and coverage requirements are unchanged.

The [checked client](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Models/Tests.lean)
reads two assertions in the same scope on both selections. The first
shadows an imported inline name and holds for every permitted input.
The second uses the name. At the identity input its expansion is true
on false while the source call returns false. This refutes profile-wide
realization even for the first reading. Local realization still proves
the first assertion in both rooms. The second reading fails even local
realization at that input.

### Grouped methods and records under binders

An ambiguous class head can require every operand. The
[grouped call reader](lem-classes.md) checks the original tuple shapes,
the schemes, and the chosen factories recursively. The
[record reader](lem-datatypes.md) checks the selector path or the supplied
fields in source order. When an overwrite leaves no projection of the
old record in Core, `Combined.records` asks the linker for its term at
the nominal type. The reader still checks the original operand.
An ordinary constructor name is read at its exact global reference.
Use the separate datatype constructor proposal for its injection law.

The [sugar reader](lem-sugar.md) checks lists, sets, comprehensions,
quantifiers and do blocks with the installed pattern views and logical
supply. A second client in the same test uses a comprehension and
a complete record overwrite. The new field matches a local selector
and calls a method inside an inline and a vector. A flat triple and
a pair containing a pair erase to the same right-nested pair, but select
different dictionaries. Both targets return `[true]` and `[false]`,
respectively. Swapping their saved terms or presenting the method as
foreign text fails.

### Scalar literals and numeral methods

[`Read.Literals.proposer`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Literals/Read.lean)
uses the installed scalar symbols for unit, bit, byte characters and
decoded strings. It checks the character bound before narrowing.
Boolean literals already have an ordinary rule. Each bit profile checks
its own installed symbol. Vector displays and position rules remain
in the numeric profile.

For a decoded number `k` the reader asks the existing class adapter
to convert at the exact result type. This requires the absolute
[`Num.Numeral` declaration](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L27-L35),
an unambiguous concrete head and a resolvable dictionary. The proposal
compares the whole term including the payload and factory. The lexer
checks spelling. The reader takes the decoded value from the supplied
node and retains its spelling. Distinct valid spellings can emit the
same Core term.

`Selects` reads a dictionary from the installed table, factory
interpretations and open environment. `available` proves existence
from a conversion trace. `Selects.unique` uses uniqueness of the
table and the evidence tree. `converted_eq` and `realizes_model`
require only agreement on the scalar and data reducts over the scalar
carriers. They evaluate the dictionary's field at `k` without assuming
an arithmetic law for the instance. `realizes` discharges these
conditions for an enabled world with the installed scalar imports.

The [test](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Literals/Tests.lean)
uses a Boolean numeral instance returning true for every payload.
Kernel conversion constructs the scalar/class certificate for both
targets and rejects a substituted method with the same result.
The full Standard executable test rejects a changed payload and a
character code of 511 in place of 255.

### Search limits

The combined profile reads ordinary expressions and the extensions above.
Its coverage is partial. In particular,

* Backend quotations have no source rule here. A resolved name with a
  foreign printer directive denotes the installed symbol. Inspect
  `Standard.Linked.foreignSites` separately for external obligations.
* A size variable belongs to the numeric family judgment. The reader
  takes closed vector positions and cannot infer a free size assignment.
* Uncovered matches, refutable do without a completion, unresolved
  grouping or private exports, and schemes without a comparable saved
  body may fail. The reader does not add arbitrary values.

### Selected inline expansions

The optional [inline reader](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Inline/Read.lean)
checks the mark, lexical resolution and preferred saved body at a
reference. A marked application uses the linker's type hints and
expression hooks to propose both original operands. It checks the exact
result of `Directives.Inline.apply` and visits both source children.
It can decline if inference cannot recover an invisible type parameter,
the selected expansion changed, or the actual rewrite has another shape.

The direct meaning uses the symbol at the given substitution and
ordinary function application. `Inline.realizes_iff` characterizes
realization of **the whole profile** at every parameter list and type
assignment by satisfaction of `Inline.equations w target ns`. The
equations cover preferred saved bodies at marked, resolved spellings
in the given namespace. Necessity follows by taking an unapplied
generic reference. A single application may need fewer equations.
Beta contraction needs none. `Inline.admitted` applies when a model
contract includes these laws. `Inline.runtime_equations` supplies them
in the designated runtime. An [open-contract counterexample](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Inline/Tests.lean)
admits the identity where the saved implementation is constant true.
No semantics is assigned to a printer string by this check.

## Reproduce

```sh
lake build --wfail +Silmaril.Logic.Lem.Reconstruction.Expression.Read.Tests
lake env leanchecker Silmaril.Logic.Lem.Reconstruction.Expression.Read.Tests
lake build --wfail +Silmaril.Logic.Lem.Reconstruction.Expression.Read.LinkedTests
lake env leanchecker Silmaril.Logic.Lem.Reconstruction.Expression.Read.LinkedTests
lake build --wfail +Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Tests
lake env leanchecker Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Tests
lake build --wfail +Silmaril.Logic.Lem.Reconstruction.Expression.Read.Literals.Tests
lake build --wfail +Silmaril.Logic.Lem.Reconstruction.Expression.Read.Inline.Tests +Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Tests
lake build --wfail +Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.AlignmentTests
lake env leanchecker Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.AlignmentTests
lake build --wfail +Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Tests
lake env leanchecker Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Tests
```

See the [kernel examples](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Tests.lean)
and [source judgments](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Thms.lean).

### Intact import closure

The [opt-in driver](../../../tests/lem/ExpressionReader.lean) reads the
unchanged [Bool, Basic_classes and Function files](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library)
and one new client in reverse dependency order. Eight definition jobs
belong to the client. It checks every explicitly typed ordinary
definition job, 21 on HOL4 and 19 on Isabelle. This is an executable
regression. The mathematical predicate supply is used only for linking.
No mathematical predicates or foreign programs are run. Installation
jobs and assertions are outside these counts.

Set `LEM` to a clean checkout of the revision above. From the
Silmaril repository run

```sh
lake build --wfail +Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Thms
dir=$(mktemp -d)
f=tests/lem/library/numbers/Logical
mkdir -p "$dir/$(dirname "$f")"
lake env lean -DwarningAsError=true -o "$dir/$f.olean" "$f.lean"
LEAN_PATH="$dir:$(lake env printenv LEAN_PATH)" lean -DwarningAsError=true --run tests/lem/ExpressionReader.lean "$LEM/library"
```

### Word and Machine_word

The [library reader](../../../tests/lem/LibraryReader.lean) links
eleven unchanged files at the same pin. It checks every ordinary
definition job and every selected claim matrix, including the
[polymorphic Maybe conjunction](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L128-L131)
and the [two Machine_word bit-list assertions](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L1395-L1401).
The latter two need the original world in this run.

| Selection | Explicit signatures | Inferred signatures | All claims | Word claims | Machine_word claims |
| --- | ---: | ---: | ---: | ---: | ---: |
| HOL4 | 135 | 11 | 903 | 216 | 50 |
| Isabelle | 132 | 11 | 904 | 216 | 51 |

The driver also visits the issued code and invokes the guarded
expression callback at each original definition and claim. This
checks 1,049 expressions on HOL4 and 1,047 on Isabelle. It skips
installation jobs and supplies no whole-batch certificate for these
files. These are executable syntax checks. The driver does not
evaluate mathematical operations or prove the claims. For truth
and the distinction between linked and printed operations see the
[word library guide](lem-words.md).

```sh
root=Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined
lake build --wfail +$root.GoalTests +$root.GuardedTests +Silmaril.Logic.Lem.Library.Collections.Catalog.Thms +Silmaril.Logic.Lem.Library.Word.Configuration.Thms
lake env leanchecker "$root.GoalTests"
lake env leanchecker "$root.GuardedTests"
dir=$(mktemp -d)
export LEAN_PATH="$dir:$(lake env printenv LEAN_PATH)"
for name in library/numbers library/words standard; do
  f=tests/lem/$name/Logical
  mkdir -p "$dir/$(dirname "$f")"
  lean -DwarningAsError=true -o "$dir/$f.olean" "$f.lean"
done
lean -DwarningAsError=true --run tests/lem/LibraryReader.lean "$LEM/library"
```

Pass `--extended` after the library path to check the lexical
expression callback on 23 unchanged files. This adds the remaining
imports of `Pervasives` and five extra files. It checks the original
[four Either assertions](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/either.lem#L79-L82)
and compares the number of visited expressions with the definition
and obligation inventory. This mode skips the separate public
export lookup and uses the issued signature of each definition.
