# Ordered pattern matching in Lem

Import [`Silmaril.Logic.Lem.Pattern`](../../../Silmaril/Logic/Lem/Pattern.lean)
to check [parsed patterns](lem-surface.md) at known types and lower ordered
clauses to [Core terms](lem-core.md). `Pattern.Linker` supplies
[standard file hooks](#through-the-standard-file-linker). `Pattern.Expression` checks
[surface expressions and definitions](#checking-expressions-and-definitions)
over linked globals. The lower-level compiler has two interfaces.

- `compile D input fallback clauses` returns two terms. `defined` reports
  success. `value` evaluates to the winning body on success and the caller's
  fallback on failure. `Decision.run` observes the pair as an `Option`.
- `compileTotal D input clauses coverage` returns a single term.
  `coverage : Covers clauses` proves there is a winner for every type
  assignment, outer environment and input. `compileTotal?` supplies the
  proof automatically when `covered clauses` succeeds. Its `none` means
  coverage still needs a proof.

## Through the standard file linker

[Rules and hooks](../../../Silmaril/Logic/Lem/Pattern/Linker/Defs.lean) ·
[Source files](../../../Silmaril/Logic/Lem/Pattern/Linker/Examples/Defs.lean) ·
[Regressions](../../../Silmaril/Logic/Lem/Pattern/Linker/Tests.lean)

Use `Pattern.Linker.adapter target D` at the chosen type interpretation
`D`. The [common linker](lem-elaboration.md) handles imports, module
aliases, ordinary definitions, pending signatures and claims. The client
can arrive before its dependency or continue a checked development
with `Elaboration.linkAfter`.

```lean
module
import Silmaril.Logic.Lem.Pattern.Linker.Examples.Thms
meta import Silmaril.Logic.Lem.Pattern.Linker.Examples.Defs
open Silmaril.Logic.Lem Elaboration Pattern.Linker

def linked := linkSourcesWith (rules .hol .unit) .unit (adapter .hol .unit).hooks
  [Examples.client, Examples.library]

#guard (linked.toOption.map fun d => d.development.claims.map Claim.run) ==
  some [true, true, false]
example : (Examples.run Examples.pairMatch).toOption = some [(["A", "p"], true)] :=
  Examples.pairMatch_eq
```

The library exports a polymorphic identity and `first`, which matches
`[] | h :: _`. It binds two names with `let (enabled, sample) = (true,
[false; true])`. The client uses the imported names in patterned functions
and publishes three values with one nested product pattern. Its last claim
is deliberately false. `pairMatch_eq` proves the result of a separate
two-arm Boolean match on the bindings of a pair, starting from its source string.

| Source form | Independent obligation |
| --- | --- |
| `match u with … end` | Check `u` in the outer scope and each body in its own pattern scope. The term denotes the first successful row. |
| `let p = u in e` | Use the same relation with a single row. The new names are visible only in `e`. |
| `function … end`, `fun p q … -> e`, named function parameters | Check all arms. Fully applied to any arguments, the function returns the first match on the packed input. Repeated names anywhere in one parameter group are an error. |
| Nonrecursive `let p = u` at file or module scope | Check the annotated RHS in the preceding world. Publish exactly the typed binders, each with the value assigned by a single match of the RHS. Even a wildcard with no exported names requires a checked RHS. |

The [expression rules](../../../Silmaril/Logic/Lem/Pattern/Linker/Expression/Defs.lean)
require `Covers` and the independent `First` relation for every type
assignment and environment. `Aligned.count` accounts for all bodies,
including unreachable ones. `Aligned.winner` identifies the original
source position, bindings, result and failure of all earlier rows.
`SameScope.eval_mapped` relates the local telescope to the linker's actual
term under later extensions. The [declaration rules](../../../Silmaril/Logic/Lem/Pattern/Linker/Declaration/Defs.lean)
require a single RHS premise, exact publication and `Binds`. The checker
requires a [proof that the initializer matches](#matching-a-file-initializer). It installs
fresh definitions of the projections. `Binds.map` and `Binds.value` show
that the symbol obtained by lookup, even in a later file, agrees with any
relational match witness. The compiler may evaluate the RHS more than once.

The [linker theorems](../../../Silmaril/Logic/Lem/Pattern/Linker/Thms.lean)
also run in the other direction. Under the standalone policy, `origin`
recovers a rule and all its checked children from `Lowers` for any match,
`function`, lambda with a nonsimple first parameter or pattern `let` for
which `bindingRhs` returns `none`. `source_bindings` starts with an active
plain binding in the actual input of a checked development. When
`bindingRhs` returns `none`, it recovers `SourceBindings` for that source
path, including the extension to the final world and the lowering of the
RHS in both worlds. In a union of policies, other rules can authorize
the same forms. `declaration_after` transports a known pattern rule and
`SameScope.hol_iff` gives the encoded value of a moved term in Core's
induced sorted HOL interpretation.

### Recovering the interpretation in a complete file

Import [`Pattern.Linker.Standard.Thms`](../../../Silmaril/Logic/Lem/Pattern/Linker/Standard/Thms.lean)
for results about [`Standard.linkSources`](lem-standard.md). For its returned
`Standard.Linked` development, the following results need no assumptions
about the behavior of individual hooks.

- `standard_bindings` takes an occurrence of an active plain declaration in
  the parsed files and a proof that `bindingRhs` returns `none`. It gives
  `SourceBindings` in the final world.
- `standard_definition` takes membership of an ordinary definition job
  and `Encloses` for its RHS. It gives a `SavedBody` with the original
  key and declared signature when present. The body agrees with the
  linked symbol at every type assignment. It has an `EnclosedOrigin`.
- `class_origin` applies to a checked `Classes.Adapter.ChildOf` from a
  qualified definition or instance field. Supply `GovernedExpr.standard`
  for the enclosing policy. The typed term retains the original dictionary
  locals through later extensions. The class adapter's `Realizes` relates
  this body to the installed symbol applied to its dictionaries.

`Encloses` permits leading lambda parameters and transparent parentheses,
blocks and type annotations above a required node. For example, in
`pairCompare cmpa cmpb (a1, b1) (a2, b2)`, the first two parameters
can be ordinary binders. `EnclosedOrigin` follows these as actual Core
lambdas down to an `Origin`. At that node `Origin.denotes` gives the
first-match rule and checked children in their scopes. The value is
preserved for every type assignment and local environment. This inversion
does not search arbitrary subexpressions.

For a custom policy, inclusion lets the hook produce a valid derivation.
To invert that derivation, `GovernedExpr` and `Governed` exclude direct
rules at the node and require a step with the pattern semantics and its
children. Combine the [component proofs](../../../Silmaril/Logic/Lem/Pattern/Linker/Composition/Thms.lean)
by `union`. Use `origin_in`, `enclosed_origin`, `definition_origin`,
`premise_origin` or `source_bindings_in` with the resulting proof.

```lean
import Silmaril.Logic.Lem.Pattern.Linker.Composition.Thms
open Silmaril.Logic.Lem Pattern.Linker

example (P : Profile) (t : Surface.Target) (D : Core.TypeModel)
    (e : Surface.ExprNode) (h : Encloses e) :
    GovernedExpr P ((rulesWith P t D).union (Classes.Adapter.rules t) rfl) e :=
  .union .self (.classes h) rfl
```

### Combining pattern views

Use `Elaboration.Adapter.combine` for independent features. The recursive
checker invokes the combined hooks on the input and every arm. The
pattern component requires `Rules.Included`, `Component.declarationStep`
and a faithful import of its unnamed Boolean, natural and list operations. `World.dataLaw` supplies
pair projections, conditionals and natural values. The standard profile
resolves annotations in the current namespace and fails on visible
constructors without certified operators.

For shared nominal symbols, `Profile.on M obs extend` fixes the additional
model, observations and resolver extension. `attach base profile supply`
passes the companion component to `supply` in each world. It can obtain an
`ImportAt` from the carrier equality and `Component.includes`.
The [unit example](../../../Silmaril/Logic/Lem/Pattern/Linker/ImportTests.lean)
attaches to the scalar library for both prover targets, checks the saved
body of a projected definition and proves
coverage using the singleton carrier. For a custom policy use
`rulesWith` and `hooksWith` directly. The identity and specialization
of extra names are the profile's responsibility. Refutable views without
a proved route can match but contribute no coverage evidence.

Ordinary definitions retain principal inference where the linker supports
it. A single pattern can also suggest a complete input type from explicit
annotations, Boolean literals, supported unit and character literals, natural offsets, products, lists and
fully applied constructors with visible monomorphic signatures.
File patterns can use pending monomorphic signatures or
[generalize the complete initializer](#polymorphic-pattern-exports). This profile handles active plain bindings only. It leaves
recursive groups, overloaded expression literals and type declarations
to other adapters. Inactive patterns with no supported lexical reservation
are rejected. Explicit matches and function parameters require global
coverage by default. A local binding can also carry a [proof for its
initializer](#successful-constructor-lets). The two [optional
policies](#explicit-partial-matches) each add one expression rule.

### Unit and destructuring lets

Both Standard selections accept the unit literal as an exhaustive pattern.
In the following Lem source, `pass` has type `unit -> bool -> bool`.

```text
val pair : bool -> bool * bool
let pair b = (b, false)
let pass () x =
  let (x,y) = pair x in
  let (x,y) = (y,x) in
  if x then false else y
```

The [unit theorems](../../../Silmaril/Logic/Lem/Pattern/UnitLiteral/Thms.lean)
require an import of the scalar model in the current frame.
`UnitLiteral.resolves_iff` characterizes the expected type exactly as
`Library.Scalar.unit`. `matches_at` says that every input at that type
matches and the resulting environment equals the original one.
The singleton proof justifies the unconditional test and coverage of the
whole carrier. Other nominal types can also be singletons, but `()`
cannot decompose them.

For any fuel, initial constraints and scope,
[`Constraints.constrainMixed_letIn`](../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/Thms.lean)
equates inference for a local binding with inference for a one-arm match.
The initializer sees the old scope. Only the body sees the new names.
The monomorphic pass requires a unique solution on the allocated interval.
The checker still validates the source, pattern coverage and tuple groups.
The [linked test](../../../Silmaril/Logic/Lem/Pattern/UnitLiteral/Tests.lean)
proves that the exported `pass ()` is the Boolean identity and checks
both assertion outcomes. The [PPC test](../../../tests/lem/examples/Compatibility.lean)
uses the original [`fresh_var`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefValue.lem#L56-L58)
in a declaration slice. The kernel checks the Isabelle export as
`unit -> id_state -> value * id_state`. A separate executable client
checks the type and three observations on both selections after two
calls. The separate HOL slice omits the unavailable `lxor` call in the
rest of MachineDefValue. See the [replay commands](lem-words.md#ppc-bitwise-compatibility).

### Successful constructor lets

The [pinned Exps file][expsLet] contains

```text
let test67a = let Just (x : nat) = Just (2:nat) in x
```

The single pattern does not cover `Nothing`. When coverage fails,
[Standard](../../../Silmaril/Logic/Lem/Standard/Views.lean) can still
prove that the initializer always matches. The [constructor
checker](../../../Silmaril/Logic/Lem/Datatype/Adapter/Expression/Guard.lean)
requires a visible, unshadowed unary constructor, the same specialized
introduction as the resolved pattern and an irrefutable payload pattern.
It compares typed symbols and all type arguments. The checker rechecks
the payload and the body in their respective scopes. It never evaluates
a user function to decide safety.

[`guardedRow`](../../../Silmaril/Logic/Lem/Pattern/Linker/Expression/Guard.lean)
proves the compiled test true and the value equal to the winning row
at every type assignment and outer environment. The term feeds the
payload to the pattern binders directly. `InputCoverage` requires this
visited-input property for local bindings and global coverage for cases.
An unknown initializer, a different tag, a refutable payload or an
uncomparable symbol cannot justify this shortcut. Neither optional
policy below adds a fallback for a local binding or a file pattern.

### Successful list lets

[Pats3, line 212](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats3.lem#L212)
uses a refutable pattern with a known initializer.

```lem
let test33 = let [x] = [(2:nat)] in x + x
```

Standard checks the initializer and body in their respective scopes.
[`listLength?`](../../../Silmaril/Logic/Lem/Pattern/Linker/Expression/Guard.lean)
compares the typed nil and cons operations and their type arguments
with those of the installed list library. The source literal supplies
the proposed length. The resolved pattern must have a coverage cube
whose tests all follow from the nil and cons tags down that spine.
This works for empty and longer literals, aliases and cons prefixes.
Element values can depend on outer binders. Length alone cannot justify
a literal test on an element, even one that happens to succeed.

[`list_hit`](../../../Silmaril/Logic/Lem/Pattern/Linker/Expression/Thms.lean)
proves the test true and the selector-based term equal to the first
source row for every type and local assignment in the designated model.
There is no miss branch or change to the policy for explicit matches.
The [named example](../../../Silmaril/Logic/Lem/Pattern/Partial/Pats3.lean)
links the original binding with reduced imports on both selections.
It checks the installed numeral conversion and addition, proves the
value is 4 and transfers the equation to both induced readings of the
saved body. It does not validate native printer output.

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Partial.Pats3 +Silmaril.Logic.Lem.Pattern.Partial.Tests
```

### Byte characters in both standard targets

`Standard.linkSources` and `Standard.linkAfter` accept bare character
literals and the same patterns nested in constructors. For example,

```lem
let dash = function #'-' -> true | _ -> false end
let startsWithDash xs = match xs with #'-' :: _ -> true | _ -> false end
```

`Standard.Prepared.stringViews` supplies the scalar import even without
a source import of String. A custom profile can use
[`Pattern.Character.extend`](../../../Silmaril/Logic/Lem/Pattern/Character/Defs.lean)
with that import and its resolver. The internal Core operation
`Scalar.charCode` observes the byte as a natural. `Primitives.natEq`
then tests it without looking up a source equality dictionary or
`String_extra.ord`.

[`resolves_iff` and `resolve_char`](../../../Silmaril/Logic/Lem/Pattern/Character/Thms.lean)
characterize success at exactly `Scalar.char` and codes below 256.
The [decoded code][chars] determines the pattern, including for
equivalent escape spellings. `matches_code_at` proves the original
code comparison and unchanged bindings in any frame with the stated
scalar and primitive interpretations. This literal contributes no
coverage evidence. Even a table listing every byte needs an independently
proved cover, such as a final wildcard.

The [replay](../../../Silmaril/Logic/Lem/Pattern/Character/Tests.lean)
compares [the original `integerOfChar`][digits] to `Numbers.Decimal.ofChar 0`
on all 256 bytes for each target. Zero is the scalar model's chosen
integer result for `failwith`. Separate clients test the two original
minus patterns and inspect the bound tail of a list or a registered
`cons_string`. These clients do not implement the recursive parser.

### Exact string patterns

In [`pats.test7`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats.lem#L43-L48)
the input `"123"` matches the second row. Standard reads literal
patterns on the same nominal string carrier as literal expressions.
The pinned [lexer](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/lexer.mll#L283-L289)
requires valid UTF-8 after unescaping. The
[typechecker](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L922-L923)
keeps both the decoded text and the original spelling.

[`StringLiteral.extend`](../../../Silmaril/Logic/Lem/Pattern/StringLiteral/Defs.lean)
converts the input using the imported scalar `toCharList` symbol.
The existing list pattern tests one character per decoded byte
and checks for an empty tail. No class equality, Unicode normalization
or coverage evidence is added. Both `"é"` and `"\xC3\xA9"` match
the same two bytes. The first matching row still wins.

[`resolve_string`, `resolves_iff` and `matches_bytes_at`](../../../Silmaril/Logic/Lem/Pattern/StringLiteral/Thms.lean)
identify the generated pattern, require the exact nominal carrier
and prove equality of the whole byte list with no change to local
bindings. The hypotheses are the scalar import and the resolver's
data and pattern primitives. The [two-file regression](../../../Silmaril/Logic/Lem/Pattern/StringLiteral/Tests.lean)
checks empty, shorter, longer, reordered and escaped inputs, a
constructor payload and conflicting or uncovered rows. The laws
describe the Core tests. They make no claim about backend
printer output.

### Inferring a type from all arms

With no `val` or source type annotations, the common linker can ask
[`Linker.Constraints.proposeWithSignatures`](../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/Mixed.lean)
for a scheme. It first tries the
[ordinary collector](../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/Check.lean).
This covers a match or `function` under leading parameters
and a lambda with patterned parameters. For example, the last arm of
[Lem's unsigned option comparison][mbCompare] constrains the type of
`cmp` and the first three fix its result.

```lem
let maybeCompare cmp x y = match (x,y) with
  | (Nothing, Nothing) -> EQ
  | (Nothing, Just _) -> LT
  | (Just _, Nothing) -> GT
  | (Just x', Just y') -> cmp x' y'
end
```

The scheme is `('a -> 'b -> ordering) -> maybe 'a -> maybe 'b -> ordering`.
The two payload types are independent. [The sum comparison][eiCompare]
has four independent parameters, two for each payload comparator.

The collector assigns fresh variables to each use of a visible ordinary
constructor scheme. It handles nested applications, tuples, lists, cons,
Boolean and supported character literals, aliases, variables and wildcards. Each row starts with
the preceding locals and binds names only in its own body. The inputs
share one type and the results share another. The inline checker's
signature lookup also handles marked constructors and functions.
Dictionary calls decline this first proposal. The collector does not infer a
source tuple arity for overload selection. Unsupported patterns or an
unresolved body anywhere in the table decline the whole proposal.

[Proofs for the joint constraints](../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/Thms.lean)
apply to any `Solution` of the table and extra equations.
`Table.original` preserves the ordered rows. `Solution.all_rows` gives
Core typing and lowering of each original body in the proposed scope
over ordinary signatures. `use_typed` does the same for the scrutinee
when its equations are included. `specialize` covers every substitution
into the exported scheme. With `visible`, agreement on the exported
type determines every allocated variable (`determines`). Hidden type
arguments cannot introduce extra parameters.

For a local patterned lambda or `function` with no signature or
complete domain hint, `Constraints.parameterType` solves the same
equations in the inherited scope. For example, both arguments of
`&&` determine the product in
[`curry (fun (x,y) -> x && y) true false`][curry].
Only a type without residual variables can guide this local check.
`Solution.determined_of_closed` proves that visibility and closure
make every allocated variable independent of the residual assignment.
The enclosing type parameters stay rigid. An explicit expected type
always takes precedence.

Only a type passes through [`Hooks.propose`](lem-elaboration.md).
The original definition must lower with the quantified variables rigid,
all parameters used, all pattern views resolved and coverage proved.
`Linker.standard_definition` gives the same first-match interpretation
as for an explicitly signed definition. Principality of the unifier
applies to the generated equations. Principality among all possible
source lowerings remains open.

Within an expression, `Constraints.inputHint` can recover a missing
constructor instantiation from the bodies, and `resultHint` can infer
a result from later arms when the first is ambiguous. Both preserve
the rigid parameters of the enclosing definition. The composed checker
rechecks the input and every arm. For a lambda without a signature,
[`Linker.matchDomains?`](../../../Silmaril/Logic/Lem/Pattern/Linker/Expression/Check.lean)
can also distribute a single complete monomorphic row type to parameters
named in the scrutinee. This search stops at intervening binders.

The [kernel example and rejection tests](../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/Tests.lean)
include an unsigned comparator on a triple and prove both outcomes
for arbitrary pointed carriers. See the [constrained comparison](../../../Silmaril/Logic/Lem/Pattern/Linker/TupleTests.lean)
for the separate class route. Removing a dictionary constraint or an
arm needed for coverage makes that file fail to link.

### Partially typed tuples

Lem [permits typed patterns](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/built-doc/lem-manual.html#L422-L432)
and [equates all match domains with the input type](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1317-L1334).
In [`pats.test6`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats.lem#L37-L41),
the last numeral in `((1:nat),true,1)` gets its type from the pattern
`(x,_,(1:nat))`. The mixed collector visits each tuple component
separately, then uses the same product as the pattern collector.
[`product_eq_iff`](../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/Thms.lean)
proves that at equal arity, for every interpretation of type variables,
equality of the products is equivalent to componentwise equality in order.
Grouping, the actual numeral instances and all rows are checked on the
original syntax. No numeral defaults to the type of its neighbour.

In [`exps.test64`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/exps.lem#L16)
and [`coq_exps_test.f`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/coq_exps_test.lem#L14),
`fun ((x,(y:nat)),z) -> x` has type `(('a * nat) * 'b) -> 'a`.
When monomorphic synthesis fails and annotations occur only on formal
patterns, the existing [ground binding check](lem-elaboration.md)
permits a proposal with independent parameters for `x` and `z`.
At least one formal must lack a whole-pattern ascription. Fully
ascribed domains keep their original grouping errors.
Each annotation must form with empty parameter contexts. The exported
type must determine its grouping and use every proposed parameter.
The [regression](../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/Tests.lean)
proves the projection for arbitrary pointed carriers and exercises
dictionary choice, row priority and conflicting annotations on both targets.

### Nested constructor matches with overloaded arms

The [pinned backend example][cc3] is missing the last row below.
With that row added, both standard targets infer
`test_const2 : t (t nat) -> nat`. The payload of `CC2` fixes the result
type. The public signature of `(+)` then fixes both uses of `y`.

```lem
open import Num
type t 'a = CC1 | CC2 of nat | CC3 of 'a
let test_const2 xx =
  match xx with
    | CC1 -> 1
    | CC2 x -> x
    | CC3 (CC3 y) -> y + y
    | CC3 (CC2 x) -> x
    | CC3 CC1 -> 1
  end
```

`Constraints.mixedType` tries a monomorphic proposal after ordinary
generalization declines. `mixedHints` can also determine the input
and result of a local match or `function`. Each nested match starts
with its enclosing bindings. Siblings see only their own new names.
The common [`matrixHint`](../../../Silmaril/Logic/Lem/Elaboration/Code/Claims.lean)
supplies public source signatures and leaves numeral types open.
An offset binds a name at its input type. The resolver still checks
that type, the literal or offset, and the actual constructor view.

[`Constraints.Shape.solveClosed_iff`](../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/Thms.lean)
characterizes the monomorphic test exactly. The finite equations
must have a solution, and all solutions must agree on every allocated
metavariable, including hidden instances. Enclosing type parameters
are rigid. This test supplies no dictionary, tuple grouping, coverage
assumption or Core term. The composed checker must lower every
original expression, including each unreachable arm.

[`Generated.matches_payload`](../../../Silmaril/Logic/Lem/Pattern/Generated/Thms.lean)
characterizes a match by the tag and ordered fields of the datatype
tree. The nested pattern must match the packed fields and produce
exactly the indicated environment. `matches_make` eliminates a
known constructor and `matches_nullary` preserves the incoming
environment. These laws require a realized datatype group, faithful
import of its symbols and the correct zero or nonzero arity.
`test_payload_iff` additionally needs the Core data import and
characterizes the compiled test on any typed input term. None of
these results needs an exhaustiveness hypothesis.

Coverage uses the datatype adapter's
[proved tag and payload routes](../../../Silmaril/Logic/Lem/Datatype/Adapter/Coverage/Thms.lean).
Recursive types need only the observations along the finite pattern
paths. The [binary-tree example](../../../Silmaril/Logic/Lem/Pattern/Linker/Examples/Tree/Defs.lean)
starts from an unsigned definition of `choose` on `Leaf` and `Node`.
[`Linker.Examples.Tree.linked_ok` and `tree_eq`](../../../Silmaril/Logic/Lem/Pattern/Linker/Examples/Tree/Thms.lean)
check the literal source and its inferred `tree bool` argument on the
standard HOL target. `exhaustive` reduces every input to a constructor.
Applying it to each child yields these five cases for the actual export.

| Input | `choose` |
| --- | --- |
| `Leaf a` | `a` |
| `Node (Leaf a) (Leaf b)` | `b && a` |
| `Node (Leaf a) (Node x y)` | `a` |
| `Node (Node x y) (Leaf b)` | `b` |
| `Node (Node x y) (Node z w)` | `false` |

The five `choose_*` theorems hold for arbitrary Boolean labels and
subtrees. The kernel checks the allocated layout and the export's
conversion to the generated tests and projections. The datatype laws
then eliminate the fallback on all five forms. The [regressions](../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/NestedTests.lean)
check rejection when the last row is removed and prove the value of
a nested match on lists of arbitrary length.

The [constructor replay](../../../tests/lem/PatternConstructors.lean)
uses the original `test_const1`, [`test22`][c3], the completed match
above and a client of OCaml Light's recursive [`typexpr`][typexpr].
It checks 16 observations in a separately linked file against pinned
OCaml. The Lean replay selects just the required declarations of
`Num` and the datatypes. On the unmodified `test_const2`, Lem warns
about `CC3 CC1` and OCaml raises `Match_failure` on that input.
Both standard targets reject the definition with
`pattern coverage unproved`. No fallback row is inserted by the linker.

## Checking expressions and definitions

[Checker](../../../Silmaril/Logic/Lem/Pattern/Expression/Check.lean) ·
[Linker interface](../../../Silmaril/Logic/Lem/Pattern/Expression/Linked.lean) ·
[Theorems](../../../Silmaril/Logic/Lem/Pattern/Expression/Thms.lean) ·
[Two-file example](../../../Silmaril/Logic/Lem/Pattern/Expression/Examples/Defs.lean)

In the example, `base.lem` exports the polymorphic identity `id` and
`zero = false`. The [file linker](lem-elaboration.md) supplies its definitions
and the original visibility rules for this client.

```lem
import Base
module B = Base
val choose : forall 'a. 'a -> list 'a -> 'a
let choose fallback xs =
  match B.id xs with [] -> fallback | h :: _ -> B.id h end
val select : (bool * list bool) -> bool
let select (v, xs) = let (a, b) = (B.id v, xs) in choose a b
assert empty : select (true, [])
assert first : select (B.zero, [true; false])
assert last : select (true, [false; true])
```

```lean
module
import Silmaril.Logic.Lem.Pattern.Expression.Examples.Thms
meta import Silmaril.Logic.Lem.Pattern.Expression.Examples.Thms
open Silmaril.Logic.Lem.Pattern.Expression.Examples

#guard (run client).toOption == some [true, true, false]
#guard (pick clauses true false true).toOption == some false
example (x : Bool) : neg x = some (!x) := neg_eq x
```

The last theorem includes parsing the text
`let f = function true -> false | false -> true end`, checking both arms,
certifying coverage, compiling and evaluating. The client observes assertion
values. A label or a successful type check supplies no proof of an assertion.

| Entry point in `Pattern.Expression` | Input and result |
| --- | --- |
| `linked before after ns ps fuel` | Make a context from `dev.files.extension`, an extension starting at `withPatterns dev.world`, the visible namespace, rigid type parameters and a depth bound. Initially use `.id _` for `after`. The imported symbols retain their meanings. |
| `C.check fuel r locals e` | Check a parsed expression at type `r`. `C.synth` can infer a result without a hint. |
| `C.binding fuel b r` | Check a parsed named definition with patterned parameters or a value expression. |
| `C.clauseBody fuel locals name a bs` | Check a group of parsed function clauses at the complete type `a`. `C.clauses` takes a parameter telescope and a result type instead. |
| `definition before after fuel key ns spec rhs` | Consume the four fields of a layout definition job. Return a fresh definition with evidence of successful synthesis and signature agreement. Extend the world with `d.val.extension`. |
| `admit R locals a r body rows span` | Use a different expression checker as the body callback. Return a `Matrix` with the exact arm correspondence and semantic coverage, or a source diagnostic. |
| `admitWith R locals a r body rows span` | Give the body checker the original pattern of each arm. `RowMatrix.winner` recovers that pattern, body and environment at the first matching index. |

`match` and local `let` check the input in the preceding scope.
`function` checks the original arms. `fun` and named clauses pack multiple
arguments into a right-associated tuple for **one** linearity and coverage
check per row group. Every body is checked, even after an irrefutable row.
Each domain requires an arrow signature or parameter annotation. Without
a result hint the first arm must synthesize the result type. A local
constructor application written as a function head is reclassified as
a pattern, following [upstream binding resolution][bindings].

`Context.identifier_spec` gives nearest-local or canonical global lookup.
[Rank-one inference](lem-inference.md) solves applications of resolved
symbols, variables and built-in data operations. `inferred_spec` guarantees
preservation of the resolved input and unambiguous specialization. Mixed
applications with annotations or binders use bidirectional checking.
Numerals specialize to naturals. Infix operators, including expression
`::`, require a visible symbol. List syntax uses the Core list library.

`Context.match_spec`, `let_spec`, `cases_spec`, `lambda_spec` and
`clauses_spec` recover the covered matrix that produced the term.
`clauseRows_spec` recovers the name, arity, patterns and annotated RHS of
the original clause at each position. `Matrix.atInput_iff`, `fn_iff` and
`curried_iff` identify the value with `First`. `Matrix.winner` exhibits the
source arm and its bindings and rules out every earlier row.
`Matrix.apps_hol_iff` transfers the fully applied function to the induced
internal HOL model. Abstraction uses a type-preserving renaming after
resolving the body. The generated argument has no source name.
`Definition.denotes` identifies the fresh symbol's interpretation after
any further ordinary linker extension.

The sibling checker does not change the linker's default lowering rules.
Its supplied context knows the initial types and ordinary linked values.
Additional constructor, field and nominal type profiles require a configured
resolver. The optional example registers the same constructors in expressions
and patterns. A clause group must have one name and arity. Its API takes the
scope from the caller and supplies no recursive binding or termination
proof. The example uses the repeated `let rec … and …` syntax without calls
to the function being defined. Use the standard file hooks above for
top-level destructuring and unsigned functions. Unrestricted inference
through pattern binders remains open.

## Try an overlapping match

The [examples](../../../Silmaril/Logic/Lem/Pattern/Examples.lean) install
a nominal packet type in Core's `TypeModel`. `Tag` takes a natural and a
Boolean. The test client parses a complete match and checks local variables
and natural numerals as bodies.

```lean
module
import Silmaril.Logic.Lem.Pattern.Examples
meta import Silmaril.Logic.Lem.Pattern.Examples
open Silmaril.Logic.Lem.Pattern.Examples
attribute [local instance] types

def rows := "Tag (n + 2) true -> n | Tag x _ -> x | Empty -> 8"

#guard (run pkt rows (some ((5 : Nat), true))).toOption == some (some 3)
#guard (run pkt rows (some ((5 : Nat), false))).toOption == some (some 5)
#guard (run pkt "Tag x _ -> x" none).toOption == some none
```

In the last test, parsing and checking succeed but the match fails.
`packetCoverage` proves coverage for a separate pair of constructor rows
by cases on the packet carrier. Neither row is a catch-all. `count` compiles
them into a closed function. `headOr_eq` proves the behavior of a polymorphic
list function on every list, including the empty one.

## Automatic coverage

[Algorithm](../../../Silmaril/Logic/Lem/Pattern/Coverage/Defs.lean) ·
[Soundness](../../../Silmaril/Logic/Lem/Pattern/Coverage/Thms.lean) ·
[Generated datatype example](../../../Silmaril/Logic/Lem/Pattern/Optional/Examples.lean)

`covered_sound` proves `Covers` from the executable check. The checker
accepts an irrefutable row or proves that the rows jointly cover every
assignment to their finite set of Boolean tests. For instance,
`[] | [true] | [false] | _ :: _ :: _` covers a Boolean list.
`(true, true) | (false, false)` leaves both mixed pairs open.
Each split specializes **whole rows** at the same path through the input.

A view can provide a `Route`. Its proof says that a conjunction of tests
suffices for the decomposition and that the payload's observations agree
with the subtree at a specified path. `Pat.cube_sound` composes these proofs.
`Cube.covers_sound` justifies the splits. Built-in routes handle both
product projections, Boolean literals, nil and cons, and natural numerals
and offsets up to `unaryLimit` (64). Larger offsets and numerals still
match. Unsupported refutable rows contribute no coverage evidence, but
remain in their original positions in the compiled decision.

[`Cube.covers_iff`](../../../Silmaril/Logic/Lem/Pattern/Coverage/Finite/Thms.lean)
proves that the total number of tests in the matrix suffices as fuel.
Success is equivalent to covering **every** bit assignment. For strict
`Expression.admitWith_iff`, the source tuple arities must agree and
every pattern and body must resolve. Then an irrefutable row or this
finite coverage condition is necessary and sufficient. Arbitrary bit
assignments can include ones no value can produce. A failed check alone
therefore gives no semantic counterexample.

To derive a certificate, use `Cube.constructor_cases` at any nested
occurrence with a nonempty finite set of tags. The last constructor
accepts the remaining tag prefix. Use `bit_cases` for nil/cons or a
Boolean and `total_under` for a projected submatrix.
`covers_constructors` composes proofs for the branches when each
guarded row includes all the tests of some original row. A row with
wildcards may thus serve several branches. Specialization retains
constraints on siblings. There is no fixed bound on nesting or the
number of tags. Splitting can take exponential time.

Both Standard targets now include [fixed-width element routes](../../../Silmaril/Logic/Lem/Pattern/Vector/Coverage/Thms.lean).
For example, the first row wins when both flags are true.

```lem
val pick : forall 'a. vector (bool * 'a) 2 -> 'a
let pick v = match v with
    [| (true,x); (_,y) |] -> x
  | [| (_,x); (true,y) |] -> y
  | [| (false,x); (false,y) |] -> x
end
```

Previously the two projections had no route for refutable subpatterns.
`Vector.indexed` uses the imported numeric projection law at every
valid index and the vector reader of the observation table. A bounded
reader only needs argument observations to the depth requested, even
inside a recursive datatype. `Coverage.slotPath_append_inj` keeps the
subtrees of distinct indices disjoint. Refutable slice patterns still
need additional routes.

[The first-row theorems](../../../Silmaril/Logic/Lem/Pattern/Occurrence/Thms.lean)
connect the tests to the environment of the source body.
`RowMatrix.reduction` applies to every assignment, environment and
input of a covered source matrix. `Aligned.first_binds` also applies
to a hit under a partial policy. Each preceding row fails. Every
binder's name and type occupy their original slot, with the unique
value reached by following the introduction and field relations of
the resolved pattern. The outer environment survives, including
shadowed names. `Pat.feed_binds` checks the generated selectors
against these same relations, and `VectorFamily.elements_occurrences`
gives the block of binders for each index. Any completion gives the
same answer on a hit in the given model. The interpretation of
foreign fields still needs its own justification.

[Regression tests](../../../Silmaril/Logic/Lem/Pattern/Coverage/Finite/Tests.lean)
prove the two-flag result for arbitrary payloads using the expression
checker and exercise both file linkers with generated variants, lists
and products inside vectors and around them. Missing rows fail strict
coverage. Wrong widths, duplicate names and out-of-range indices fail
even with point completion. A zero-width input can match a wildcard.
The pinned [grammar](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L350-L355)
and [type checker](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1124-L1142)
distinguish positional patterns from concatenation. Its
[pattern compiler](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/patterns.ml#L1428-L1437)
warns on the nested examples. Its generated OCaml matches the tested
values. Checking a source matrix here does not certify either prover
printer.

For the [nominal `Num.natural` type][natural], both standard targets
use the same unary observations and limit. Here `0 | x + 2 | x + 1`
covers every input. On 27 the second row binds 25. Its binder retains
the nominal type, including in a nested product.

In [Pats3.test61a](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats3.lem#L314-L323)
only the scrutinee `(x:natural)` has a written type. The first row
`n + 50` suggests builtin `nat`. For an unsigned function, `matchDomains?`
prefers the resolved scrutinee annotation in this case. `ascribed_offset`
proves the domain choice for a single bare parameter with the same spelling
and no constructor binding. The checker still verifies the original scrutinee,
every row and the coverage obligation. The [regression](../../../Silmaril/Logic/Lem/Pattern/NominalNat/Tests.lean)
checks the exported nominal type and the first matching row across all interval
boundaries on both targets.

[`Pattern.NominalNat.extend`](../../../Silmaril/Logic/Lem/Pattern/NominalNat/Adapter.lean)
uses the scalar library's numeral conversion, both order comparisons,
addition and truncated subtraction. `observed` proves the required
bits for the shared datatype and string table.
[`matches_numeral` and `matches_offset`](../../../Silmaril/Logic/Lem/Pattern/NominalNat/Thms.lean)
give the exact environment and arithmetic relation in any frame with
the scalar import. For another nominal type, `Resolver.offset?` requires
an introduction function and a proved inverse. The client must still
justify that introduction as the intended shift. When no inverse is supplied,
[guarded numeric patterns](lem-number-patterns.md) use the selected
numeral, order and subtraction dictionaries. No law for arbitrary
overloaded arithmetic follows from sharing a carrier.

The [optional type adapter](../../../Silmaril/Logic/Lem/Pattern/Optional/Thms.lean)
uses [Core's generated datatype operators](../../../Silmaril/Logic/Lem/Core/Datatype.lean).
Given a realized declaration with a nullary constructor followed by a
constructor carrying its sole type parameter, it derives both tests and
the payload selector from the actual case term. A supplied term provides
the selector's value on a miss. `Optional.defaultTerm` builds one for
any type from the existing total list selector and the empty list. `Optional.cases`, `cases_empty` and
`cases_wrap` prove exhaustiveness and computation. `Optional.head`
specializes either constructor for the resolver. Install
`Optional.observations` and use `Optional.tracks` to certify nested
decompositions, such as `Absent | Present false | Present true`.

Observations are shared across all rows and used only in the proofs.
The default for other nominal heads reveals no information. Splitting
can take exponential time and considers even unrealizable assignments.
A negative result leaves the explicit `Covers` interface available.

## From source to scoped clauses

[Resolver API](../../../Silmaril/Logic/Lem/Pattern/Resolver/Defs.lean) ·
[Order and scope laws](../../../Silmaril/Logic/Lem/Pattern/Resolver/Thms.lean)

1. Supply a `Resolver M n` for the linked fragment and its model. `head?`
   retrieves a constructor profile before specialization. `member?` returns
   a canonical field key and a typed projection. `annotation?`, `constant?`,
   `vector?` and `width?` provide information from type and name resolution.
2. `R.resolve locals source ty` returns a typed `Pat M ty` with a proof
   that its binding names are distinct, or a located diagnostic. A lexical
   local shadows an unqualified constructor. A bare name without a saturated
   constructor interpretation can bind. Qualifying a name or supplying
   arguments requires a constructor. A saturated constructor at the wrong
   type is an error.
3. `R.arms locals a r body rows` accepts the arms of `Surface.ExprNode.cases`.
   The client checks each right-hand side with `body scope rhs`, returning
   a `Core.Term F scope.ctx r`. `Pat.scope_eq` places the new bindings ahead
   of the outer locals, most recent first. `Locals.lookup_iff` characterizes
   nearest-name lookup and `Locals.ctx_get` gives the type at that index.
4. Pass the clauses, `R.data` and the typed scrutinee to the compiler.
   `Resolver.arms_spec` preserves row count and position. On success,
   `Resolver.winner` exhibits the original parsed arm at the winning index,
   the checked pattern and body, their environment and value, and failure
   of all earlier checked rows.

| Pattern | Checked interpretation |
| --- | --- |
| Wildcard, variable, alias | Ignore the input, bind it, or bind the whole input after matching the subpattern. |
| Parentheses, annotation | Remove grouping. Require the resolved annotation to equal the expected Core type. |
| Constructor | Check saturation and the result type. Pack multiple arguments into a right-associated product. A single product argument retains arity one. |
| Tuple, record | Match projections in source order. Record fields may be omitted. Reject repeated canonical keys, including aliases. |
| List, cons | A sequence ends in an empty-list test. Cons exposes the head and tail only on success. |
| Literal | Compare with the closed value. Booleans and naturals have built-in tests. Other carriers need a resolved `Constant`. The example includes decoded strings. |
| `x + k` | On naturals, match exactly inputs of the form `x + k` and bind the difference. |
| Vector, concatenation | Require the element count or sum of segment widths to equal the specialized width. Infer at most one unknown width from the remainder. Reject an ambiguous split or an out-of-bounds slice. |

For two or more components, `Resolver.resolve_tuple` equates the entire
result with resolution of a right fold of binary tuples at the same span.
In particular, `(x, y, z)` uses the Core layout `(x, (y, z))`. A grouped
first component stays grouped. `Resolver.resolve_pair_iff` resolves both
parts in the outer lexical scope. `Pat.linear_pair_iff` requires linear
parts with disjoint binder names. `Pat.matches_pair` threads the resulting
environments from left to right. These laws hold for arbitrary types and
resolvers, including when the last component is itself a product.

The [Lem type checker][tuples] distinguishes tuple arities. For example,
`let (x, y, z) = (true, (false, true))` is a type error. The common
linker's `checkTupleShape` checks a visible scrutinee or RHS against
`Linker.tupleTemplate`. A binder leaves a hole for a whole product.
`Linker.checkParameterShape` checks arrow domains of a pending ordinary
signature against leading parameters or `function` arms. For an annotated
pattern, `Resolver.resolve_typed_iff` requires `agreesOnTuples`, equality
of the resolved Core type and successful resolution of the unchanged
subpattern. `Resolver.agreesOnTuples_tuple_iff` gives length equality
and agreement of every corresponding component.

Even when a scrutinee is a variable, all arms constrain the same input.
For example, the following definition is rejected. The first arm requires
a triple and the last requires a pair. An intervening wildcard cannot
hide the conflict.

```lem
let pick x = match x with
  (true,false,true) -> false | _ -> true | (a,(b,c)) -> b
end
```

[`TupleArity.ofPattern`](../../../Silmaril/Logic/Lem/Pattern/TupleArity/Defs.lean)
collects explicit lengths by position in the input type. Tuple components
have separate positions. Sequence elements share one position, including
the head of a cons and the elements of its tail. Constructor arguments
and record fields retain their source spelling. A wildcard or bare binder
adds no length. Parentheses and aliases preserve the inner pattern.
Annotations contribute visible groups in tuple and list types.

[`TupleArity.consistent_iff`](../../../Silmaril/Logic/Lem/Pattern/TupleArity/Thms.lean)
proves the check exact for these positions. `Expression.Matrix.arities`
and `Linker.Destructures` retain the proof. Given a world with the
standard policy and a lowering of a match or `function`,
[`Linker.standard_case_arities`](../../../Silmaril/Logic/Lem/Pattern/Linker/Standard/Thms.lean)
recovers it from the source judgment. `Expression.Rows.tuple_lengths`
gives equality for two tuple rows. `Rows.agree` and
`TupleArity.component_iff` apply to nested positions.

The positional check does not expand type aliases or identify alternate
spellings of constructors or fields. For a match or destructuring let,
the standard linker also checks the input key, using signatures, local
binders and [inferred exports](#inferred-exports-and-reexports). It
rejects an ambiguous input whose grouping cannot be recovered, even
for a single row. Core matching uses the right-associated layout.

[VectorFamily](../../../Silmaril/Logic/Lem/Pattern/Vector/Defs.lean) requires
extensionality by position and a law that index `i` in a slice reads index
`start + i` in the original vector. The example uses Core's sized `Fin k`
function carrier. Segment bindings keep their vector type.

### Grouping in individual arms

The two occurrences of `x` in this definition have the same Core type.
The first arm binds a flat triple, and the second binds a pair whose
last component is a pair.

```lem
val pick : (bool * (bool * bool * bool) * (bool * (bool * bool))) -> bool
let pick p = match p with
  | (true,x,_) -> match x with (_,v,_) -> v end
  | (_,_,x) -> match x with (_,(_,v)) -> v end
end
```

The [kernel example](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Tests.lean)
proves that the linked function returns the middle component of the
first payload on `true` and the last component of the second on `false`.
Both rows match on `true`.

`Linker.expressionHookKeys` uses the common `RecurKeys` callback.
For a match or local let, it reads the input key in the preceding scope.
For a function it consumes one arrow per parameter. It passes the
remaining result key to every body, including unreachable arms. When
an overloaded body prevents joint inference, a monotype proposed for
the scrutinee alone can guide the same recursive check. The grouped
checker retries only when it can recover a key at the proposed type.
In particular, a list literal with several elements must have a common
group even when the row supplies an annotation.

[`Linker.Keys.Projects`](../../../Silmaril/Logic/Lem/Elaboration/Shape/Pattern.lean)
describes binder positions through aliases, annotations, tuples, cons
and list patterns. [`Hints.origin` and `suffix`](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Thms.lean)
show that a key for a new slot has a path in this row and lowers to
that slot's carrier. Old slots follow the common linker's forwarding
rule. A shadowed spelling cannot supply a missing key. A pattern
annotation alone cannot establish the grouping of an unknown scrutinee.
When grouping inside a nominal argument is ambiguous,
[`Keys.domains`](../../../Silmaril/Logic/Lem/Elaboration/Shape/Pattern.lean)
specializes the constructor's original scheme at the grouped result.
`Projects.argument_iff` traces each field through the same canonical
constructor and installed scheme in the preceding world. This applies
recursively, even for a constructor that permutes its parameters.
For the standard sized vector, `Projects.vector_iff` and
`Projects.segment_iff` preserve the element key through indexing
and segmentation. The segment widths must sum to the original width.
The reader can recover one missing width from the rest.

#### Datatype fields

A single row can disagree with a record declaration even when the
nominal input type has no parameters. For instance, the Standard
linker accepts this definition.

```lem
type cell = <| pos : bool * bool * bool |>
val pick : cell -> bool
let pick x = match x with <| pos = (_,b,_) |> -> b end
```

Changing the pattern to `(_,(b,_))` fails. This also holds for
`Box of (bool * bool * bool)` and for a field of type `'a` in
`cell (bool * bool * bool)`. See the [pinned field rule][fieldRules] and [tuple rule][tupleRows].

The [datatype publication](../../../Silmaril/Logic/Lem/Datatype/Adapter/Setup/Scope.lean)
freezes each field at the original parent’s profile.
`constructor_origin` and `selector_origin` recover the source parent,
label and ordered annotations from the ordinary publication tables.
`indexed_constructor_origin` and `indexed_selector_origin` do the same
for parents with length parameters. `Member.FieldOf` pairs
`Datatype.Source.KeyOf` for the symbolic key with `Datatype.Source.Forms`
for its lowering. Both judgments use the declaring type environment.
The ordinary tables specialize the empty size vector. Ordinary
constructors with unique grouping need no saved key.

The term checker and Sugar share `Namespace.fieldAt` with the pattern
reader. A field label is distinct from a value. `Namespace.fieldBinding`
looks up its scheme in the resolved module by canonical identity.
`Keys.selector ns label input` takes a grouped input and returns a
grouped field with evidence of `Keys.Selects`. `Keys.Projects.field_iff`
requires a position in the original pattern and a selector at that label.
`Keys.Selects.lowered` gives one substitution for both the grouped
and Core selector types.

For a visible selector whose domain is the declared record applied to
its parameters, `Keys.Selects.instantiated_iff` characterizes **all**
possible field keys. Each argument must be valid and the field must
equal the original codomain under that substitution. The kernel example
specializes this equivalence to every candidate for `Base.pos`.
Transparent abbreviations preserve the grouping of the template and
the original arguments. For example, `duo 'a = bool * 'a` applied to
`bool * bool` gives a nested pair. An abbreviation hiding a fixed
triple carries a [checked symbolic key](lem-datatypes.md#tuple-grouping-through-type-abbreviations)
from the declaration site.

#### Length-indexed parents

An alias can reorder length arguments and compute a new one.
The field in this example has three components. Its first and last
components have different nominal sizes.

```lem
type bitmark ''w = <| flag : bool |>
type row ''r 'a ''s = bitmark ''s * 'a * bitmark (''r + 1)
type cell ''m 'a ''n = <| item : row ''n 'a ''m |>
val read : cell 1 (bool * bool) 2 -> bool
let read r = match r with
  <| item = ((x:bitmark 1),(b,_),(z:bitmark 3)) |> -> b
end
```

The [lexical lookup](../../../Silmaril/Logic/Lem/Elaboration/Scope/Defs.lean)
`Namespace.fieldBindingAt ns label input` uses the resolved label and
the sizes of the nominal input. The result is a scheme whose ordinary
parameters are still rigid. `Keys.selector` checks the entire grouped
arrow at one substitution. `Keys.constructorScheme w ns path out`
also compares the complete symbolic type and arities with the
installed constructor family. `Keys.domains` checks the number of
arguments and their original order.

The [instance theorems](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Results/Thms.lean)
characterize every candidate at every size assignment.

- `Keys.Selects.indexed_iff` assumes a visible label, its containing
  module, an indexed entry without an ordinary override, and a
  selector domain consisting of the parent at its formal parameters.
  The field is the declared codomain with the sizes evaluated and the
  valid grouped type arguments substituted.
- `Keys.Domains.indexed_iff` assumes the declared curried type and a
  `ConstructorScheme` at the nominal result. The argument list is
  exactly the specialized list from that declaration. For an indexed
  constructor this requires an installed family with the same
  unconstrained profile.

The [kernel examples](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Results/Tests.lean)
establish both sets of hypotheses through an import, module alias
and include. They quantify over every size and type substitution.
The executable fixture uses interleaved parameters, two different
lengths, a simultaneous declaration and an unreachable arm. The
optional [differential test](../../../tests/lem/patterns.sh) compares
both Standard targets with the pinned front end on eight accepted rows,
eight conflicting rows and an annotation with swapped sizes. The pin
cannot emit portable backend code for this numeric profile.

A separate wide-record test binds the final field after 32 wildcards.
The pattern reader uses `Datatype.Source.collect` so looking up a
position traverses each preceding slot at most once.
`Datatype.Source.collect_eq_gather` proves equality with the original
traversal, including its first diagnostic.

[Resolver.resolve_record_iff](../../../Silmaril/Logic/Lem/Pattern/Resolver/Thms.lean)
characterizes a resolved linear row by its ordered field projections.
Each child checks in the original lexical scope. By `Pat.matches_field`,
it matches the value of its selector, and `Pat.Matches` threads bindings
in the written order. `Resolver.resolve_record_labels` accounts for
every lookup, including wildcards, and yields distinct canonical field
keys and distinct new binder names. Kernel regressions reject an unknown
label, two aliases of one label and two fields binding the same name.

A clear nominal head can hide grouped fields. The pattern hooks
descend into those fields even when the head has no type parameters.
Without a constructor scheme the typed resolver can validate only
uniquely grouped payloads. This fallback supplies no binder projection
witness. A missing record selector cannot certify a projection.
The [datatype expression checks](lem-datatypes.md#tuple-grouping-in-constructors-projections-and-updates)
cover supplied values, updates and dotted selections. Indexed pattern
support by itself does not establish grouping of a constructor application
or infer unknown numeric lengths.

#### Simultaneous bindings

For simultaneous file bindings, `DestructuredAt.grouped` records
[`Keys.SupportedAt`](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Declaration.lean)
for every resolved binder. Each key promised by a local signature must
match the complete scheme, including its quantifier count. An ambiguous carrier requires
grouping evidence for the preceding RHS and a projection from its key.
`Keys.BinderKeyAt` requires a key for each ambiguous binder, even
without a signature. Its `origin` relates the projection to the
initializer in the scope preceding **all** the binders.
`DestructuredAt.grouped` locates these keys in the resulting world.
These checks supplement the first-match and simultaneous-value rules.

### Results of pattern expressions

The pinned checker equates the types of **every** arm of
[`function`][functionRows] and [`match`][matchRows]. The standard linker
uses one source key for an ambiguous result. For example, both rows
below produce a flat triple, even though the Core carrier is a pair
whose second component is another pair.

```lem
val turn : bool -> (bool * bool * bool) -> bool * bool * bool
let turn b t = match b with
  | true -> t
  | false -> let (x,y,z) = t in (z,y,x)
end
```

The [kernel regression](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Results/Tests.lean)
proves the result for every Boolean flag and triple. It also
proves rejection of an unsigned match with an unreachable row that
returns a nested pair after a row returning a flat triple.

[`Shape.readArms`](../../../Silmaril/Logic/Lem/Elaboration/Shape/Expression.lean)
starts each arm in the same outer scope. It reads projected keys
from the input, including constructor fields that shadow older names.
A nullary constructor introduces no binder. If there is no expected
result key, any row can propose one. This lets a later row determine
the element grouping of an earlier empty list. Every original body
must check at the chosen key. A local let checks its initializer
outside the new scope. A lambda introduces one parameter at a time.

In [`Set_extra.chooseAndSplit`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set_extra.lem#L52-L59),
`Set.split element s` has implicit dictionary arguments.
`Shape.armCarrier` can infer the initializer's type using the plain
signatures in `World.claimSignatures`. This supplies no term or key.
The checker still lowers the original call and projects the pair in the
declaring world. The result must contain a triple, so writing
`Just (lt,(element,gt))` would conflict with the signature.

The pinned [`test_as3`][as3] immediately matches one unsigned
parameter against two nested pairs with aliases. `Keys.inferParameter`
can propose a grouped arrow in this case. Only the new parameter
gets the proposed key. The composed policy then checks the entire
original function. The kernel regression proves that the actual
export returns `(z, z.2.1, z.1)` for four arbitrary pointed types.

The [result laws](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Results/Thms.lean)
invert the grouping judgment for ambiguous keys. `signed_cases`
applies even if another hook implements the match. `signed_hook`
covers delegated lets and lambdas for which the common checker
requires independent grouping. `unsigned_hook` applies to the Pattern
hook on a match, pattern function or local let with an ambiguous
result. `HasGrouping.match_rows` and `HasGrouping.function_rows`
recover all the row judgments and the keys at the checked result
type. `local_result` recovers a known enclosing key from a row
without binders. `shadow_result` requires a projection in this row
when its result name shadows a local, visible value or module.
Both name laws require a terminal identifier. A path with a value
prefix uses the datatype projection rule.
These laws supplement the typing, coverage and first-match proofs.

The reader can use an input annotation, tuple or list destructuring,
or a binder-free arm of a nested scrutinee to guide its search.
It can still reject well-typed programs if it cannot independently
recover the input or a common result key.

### Inferred exports and reexports

In `producer.lem` write `let p = (true,(false,true))`. This client
passes on both Standard targets.

```lem
import Producer
let first = match Producer.p with (x,(_,z)) -> x end
```

Changing the row to `(x,_,z)` fails. The old linker accepted both rows.
The pinned [tuple pattern rule][tupleRows] equates the type of a
pattern with a tuple of exactly its written width. A pair with a
pair inside it and a flat triple can denote the same Core data.

After layout, the [ordinary checker](../../../Silmaril/Logic/Lem/Elaboration/Code/Check.lean)
reads each ambiguous unsigned scheme in the preceding world. It rejects
an unknown grouping. `World.inferred` retains the key at the complete
scheme, indexed by canonical identity. Signed keys are still available
in the namespace. Unique keys require no stored entry.
`Shape.sourceScheme` checks the arity and body including parameter
order. A new reference must resolve in its own lexical scope.

- [`Build.inferred_origin`](../../../Silmaril/Logic/Lem/Elaboration/Thms.lean)
  takes an unsigned definition job and any key recorded for it. It
  recovers the preceding world, the lowered source at its admitted
  scheme, grouping with no locals and the final symbol. Its incoming
  invariant `World.inferredBound` holds at both linker starts and
  survives every extension.
- [`Keys.imported_iff`](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Results/Thms.lean)
  applies to an installed symbol with a stored key, any later extension
  and any unshadowed spelling resolving to that identity. At ambiguous
  grouping, the possible keys are exactly the valid substitutions into
  the original scheme. `Shape.Of.global_instance` also identifies
  the lowered instance. A local hiding the path uses the local rule.
- For a polymorphic call with a tuple inside a type argument,
  `Shape.atOperand` checks the actual operand key against the original
  arrow. A later operand can determine the domains of earlier ones,
  as in [`genericCompare`][genericKeys] on triples. `Shape.arrowProposal`
  uses the remaining arrows to suggest a substitution. The composed
  checker rechecks the function prefix and operand at their full
  types and groups. For a qualified application, `Shape.QualifiedFit` requires
  the registered plain scheme, its declared key and an exact hidden
  arrow prefix in the installed scheme. The class checker supplies
  the dictionaries. An unknown pattern input is rejected.

These are laws about the source keys used by the linker. They do
not establish principality of grouped types. An expression for which
the reader cannot recover a key can still need a signature.

#### Bare parameters used as arguments

In the pinned [Cmm model](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L301-L320),
both arms of a local match pass `X` to `setgen`. Each constructor's
payload gives that function a domain of `complete_execution`, a triple.
The two functions return different set types. Only their domains need
to agree. Here is a smaller source example.

```lem
val pick : (bool * bool * bool) -> bool
let pick (_,b,_) = b
let relay x = pick x
```

An importing file can apply `relay` to `(false,true,false)`. It cannot
apply it to `(false,(true,false))`. The original argument grouping
also matters if the result of the call is discarded.

When the parameter syntax and an immediate match leave a domain
undetermined, [Shape.Demand](../../../Silmaril/Logic/Lem/Elaboration/Shape/Demand.lean)
looks for direct applications to the bound name. It uses monomorphic
visible schemes and projected local keys. It checks each branch in
its own scope. A new binding of the parameter cuts off the search in
that scope. A new callee hides the old callee even if its key is unknown.
A nonrecursive let initializer uses the preceding scope.

The search supplies a candidate. `Shape.readExpected` constructs the
original function grouping, including the scopes and results of its
rows. For an unsigned carrier proposal, `checkBodyGroup` checks the
original body at the same scheme key that `Shape.exportKey` retains.
The proposer supplies no grouping. In particular a Boolean result
alone says nothing about the grouping of a call's argument.

The [checking laws](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Results/Thms.lean)
separate these two checks.

- `Keys.demand_origin` requires a projection from this very pattern
  for each new name. `Keys.demand_iff` requires at least one use and
  agreement of every collected key at the given carrier.
- `Keys.local_argument` applies to successful ordinary argument
  checking through `synthGroup` with **any** hook, a bare name found
  in the locals, and an ambiguously grouped carrier. It recovers the
  actual local key and an independent grouped arrow for the callee.
  `Keys.local_call` identifies both local slots when the callee is
  also a bare local. Its domain must equal the operand key, even
  when different keys have the same lowering.

Demand search is bounded. It does not infer a polymorphic callee's
type arguments or search inside quantifiers, comprehensions or
`do` blocks. In those cases a different use, an annotation or a
signature can supply the key. The ordinary checker still checks the
body. The [regressions](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Results/Tests.lean)
include a kernel proof of `relay`'s projection, two conflicting
arms, a shadowed parameter and a shadowed callee.

## What is proved

[Relations and compiler](../../../Silmaril/Logic/Lem/Pattern/Defs.lean) ·
[Denotation and coverage](../../../Silmaril/Logic/Lem/Pattern/Thms.lean) ·
[Primitive laws](../../../Silmaril/Logic/Lem/Pattern/Primitives/Thms.lean) ·
[Internal HOL](../../../Silmaril/Logic/Lem/Pattern/ToHOL/Thms.lean)

`Shape.rel` describes the input and payload. A constructor matches exactly
when applying its closed introduction term to the payload reconstructs the
input. `Pat.Matches` relates the input and outer environment to the extended
environment. `First` either uses the current row or requires that no binding
environment satisfies it before advancing. These relations do not run
generated tests or selectors. `Pat.matches_unique`, `First.unique` and
`First.spec` give unique bindings, the least matching index and its value.

The hypotheses are a fixed `TypeModel`, a total Core symbol model `M`, and
agreement of the imported libraries with their specified interpretations
(`Includes`). Every `View` carries a proof for **one** decomposition.
`ctor_iff` derives the law from acceptance and recovery on constructed
inputs and reconstruction on every accepted input. This rules out false
positives. There is no assumption of exhaustiveness or disjointness between
different constructors. A failed selector may return any value of its type.

`Pat.test_iff` characterizes existence of bindings. `Pat.eval_feed` proves
that abstracting the body and applying the selected arguments in the outer
scope gives the body value under the matched bindings. Core's conditional
combines rows. `compile_iff` and `compile_none_iff` characterize success and
failure in both directions. `compile_miss` identifies the fallback value.

With coverage, `Covers.independent` proves the fallback immaterial.
`compileTotal` reuses the first row's applied body as unreachable fallback
code. `compileTotal_iff` identifies its value exactly. `Covers.hol_eval_iff`
transfers that result through Core's translation in the induced sorted HOL
models. All functions are total. The translation can duplicate scrutinees,
selectors and bodies. These theorems specify values, without an evaluation
order or cost guarantee.

## Reading the original arms of a saved definition

Import [`Pattern.Source.Standard`](../../../Silmaril/Logic/Lem/Pattern/Source/Standard.lean)
to use the [mixed source reader](lem-expression-reader.md) with the
pattern views of a prepared Standard development. For a definition job,
use its original namespace `ns`, parameter names `ps` and RHS, and the
corresponding typed `World.bodyAt` term in the same world. With
`Reconstruction.Expression` open, the call has the following form.

```lean
let pat := Pattern.Source.standard p (.refl _) w hr hd ns ps p.hooks
Read.read w ns _ _ pat.step 64 [] Fin.elim0 rhs.val body
```

Here `hr` identifies the world's rules and `hd` its type model. In a
larger policy, pass the Standard component and the combined hooks.
Use `(pat.sum other).step` to let the other profile read a child of any
arm or a pattern inside its own children. The expressions suggested by
`hooks.runGroup` go through both an exact assembly check and recursive
reading of every child. The linker and the syntax reader each decrease
their own depth limit. `Pattern.Source.propose` also accepts an
independent callback for suggesting child terms.

The [source rules](../../../Silmaril/Logic/Lem/Pattern/Source/Defs.lean)
use the original `match`, `let`, `function` or `fun` node.
`Arms` requires a nonempty sequence of linear, resolved patterns with
consistent tuple arities. It contains no RHS translation. Each child site
fixes a source node and its own ordered context. The first child of a
match or let is the input in the outer scope. `Arms.locals` gives the
exact prefix of bound names on each RHS, ahead of the outer locals.
`Tree.typing` yields the source judgment, including each RHS, even
for an unreachable row.

The [priority rules](../../../Silmaril/Logic/Lem/Pattern/Source/Rows.lean)
use `Pat.Matches`. `Arms.Priority` excludes every earlier row.
`Arms.unique` and `Arms.binds` give a unique index and environment,
with values at the typed occurrences of the source names. The
[interpretation laws](../../../Silmaril/Logic/Lem/Pattern/Source/Thms.lean)
`input_hit`, `function_hit` and `Arms.select_iff` characterize the
result using arbitrary open child meanings. A saturated function packs
its arguments in source order. On a hit the choice of miss value is
immaterial.

`standard_licensed` derives the local lowering rule from the strict
pattern component. `realizes` proves the local value equation for the
resolver's model with faithful primitive, view and list imports.
Use `realizesAt` with `meaningAt` to transport this equation across an
equality of type models. `Licensed.sum` and `Realizes.sum` compose the
local laws. Given the ordinary data and list interpretations, `Read.Result.eval`
then identifies the direct meaning of the whole tree with evaluation of
the exact saved term.

The [kernel example](../../../Silmaril/Logic/Lem/Pattern/Source/Example.lean)
uses `Read.definition?` through a module alias. It recovers the
original export key, file and RHS, reads
`function (true,y) -> y | (x,y) -> x end` and proves the Boolean
conjunction equation for the symbol's direct source meaning. Both rows match
`(true,false)` and disagree on its answer. The
[linked tests](../../../Silmaril/Logic/Lem/Pattern/Source/Tests.lean)
exercise generated variants, polymorphic shadowing, imports, parameters and tuple
lets on both target selections. Exchanging same-typed binders or
changing or dropping a shadowed arm fails exact comparison. A callback
that substitutes an old term for an unbound name passes assembly, but
recursive reading rejects that name in the unreachable RHS.

The standalone `Pattern.Source.standard` proposes matrices certified by
`covered`. The local
strict rule permits a weaker proof for a let whose initializer always
matches. Specialized guarded-let code, optional point completions,
unavailable symbol comparisons or missing type hints can still prevent
reconstruction. Source types here are the linker's lowered types.
Original tuple grouping is checked separately during file elaboration.
The syntax reader makes no completeness or native backend claim.

### Reading successful local lets

[`Combined.reader`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Defs.lean)
and the whole-file `Combined.Guarded.expressionsWith` also reconstruct
the selector saved for a successful list or unary constructor let.
They compare the **exact term** at the parent and recursively check
both children. No point completion is needed for either rule.

* [`Pattern.Source.Guard.propose`](../../../Silmaril/Logic/Lem/Pattern/Source/Guard/Read.lean)
  keeps the usual pattern node with the initializer and RHS. For a
  refutable list let, `listRow` certifies the typed list spine and a
  match at every visited input. `Guard.evaluation` proves that replacing
  the matrix by this selector preserves the direct priority semantics.
  The same `strict` condition still applies.
* [`Guard.Unary.propose`](../../../Silmaril/Logic/Lem/Pattern/Source/Guard/Unary/Read.lean)
  records the original application and the unshadowed constructor path.
  The resolver must identify the same specialized injection as the
  pattern. The payload is checked in the outer scope and the RHS in
  the extended scope. The public constructor symbol can be a different
  copy from the datatype operation used by the linker. `Runtime.maker`
  proves the lexical head lowers to an introduction with the required
  meaning at every type and value assignment. The reader never equates
  the two symbols.

[`Unary.Row.priority`](../../../Silmaril/Logic/Lem/Pattern/Source/Guard/Unary/Thms.lean)
requires only the resolved row and irrefutability of its inner pattern.
For any payload, the complete pattern wins with the same bindings.
`Arms.binds` tracks their occurrences and `Arms.select_eq` allows any
default on a miss. Both readers supply `licensed` under inclusion of the
pattern rules, and `realizesAt` in the designated runtime. A custom client
can use `Mixed.withMaker` or keep `Mixed.proposer`, which has no unary
maker. Neither extension grants permission to partial cases or functions.
The [list](#successful-list-lets) and [constructor](#successful-constructor-lets)
checks are sufficient conditions. A successful let outside those
conditions may still lack a source tree.

[Tests](../../../Silmaril/Logic/Lem/Pattern/Source/Guard/Tests.lean) run the
original `Exps.test67a` and `Pats3.test33` with reduced imports on both
targets. Kernel equations give their recovered meanings as 2 and 4 for
any certificate at the public names. The kernel constructs a certificate
for a two-file Boolean identity that nests both lets and rejects changes
to the tag, payload and selected binder. Executable checks also cover
a short list, unknown length and a shadowed module name.

A [polymorphic regression](../../../Silmaril/Logic/Lem/Pattern/Source/Guard/Unary/Tests.lean)
links the [Maybe declaration](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L15-L17).
Both `Unary.names?` and `Runtime.maker` reject the published
`Maybe.Just` symbol in place of the allocated injection. The maker's
curried expression head also differs from that public symbol. The kernel
proves both distinctions and equality of the three functions at every
payload type on both selections.

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Source.Guard.Tests +Silmaril.Logic.Lem.Pattern.Source.Guard.Unary.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Pattern.Source.Guard.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Pattern.Source.Guard.Unary.Tests
```

#### Inferring a local initializer from its uses

The [pinned local binding rule](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1673-L1711)
checks the initializer before [extending the scope of the body](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1337-L1341).
All names from a tuple enter scope together. A local function has one
arrow type for all its uses, even when the whole definition generalizes.

```text
val pair : bool -> list bool
let pair x = let (x,y) = ([],x) in if y then x else [y]
let keep = let f _ f = f in f
```

In `pair` the second initializer component refers to the outer Boolean.
The body fixes the empty list's element type. In `keep` the initializer
returns its second argument, and the body returns the function.
[Kernel tests](../../../Silmaril/Logic/Lem/Pattern/Source/Guard/Local/Tests.lean)
recover both exact bodies and prove the results, including `keep` at
every assignment of its two type parameters.

When synthesis without a type hint fails, [`Mixed.patternInput`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Mixed/Defs.lean)
reuses `Linker.withInput` with the original binding and body as a
single row and the issued result type. This changes only the search
for a child term. All children and the exact matrix or selector still
need certificates. Missing or ambiguous proposals can still decline.

[`Guard.local_binding`](../../../Silmaril/Logic/Lem/Pattern/Source/Guard/Local/Thms.lean)
derives a unique matching environment, the occurrence of each
binder and the body's value there for arbitrary child meanings on a hit.
`Guard.eval_local_binding` derives the hit from the strict condition
for the emitted local node. In the [eleven original bindings](../../../Silmaril/Logic/Lem/Pattern/Source/Guard/Local/Original.lean),
only [Pats3.test36](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats3.lem#L217)
requires a separate file-scoped grant. Its local function takes a
singleton list pattern. The one call on a singleton cannot establish
totality on all lists.

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Source.Guard.Local.Tests +Silmaril.Logic.Lem.Pattern.Source.Guard.Local.Original
```

#### Inferring tuple grouping from a later operand

Suppose the imported `first` has type
`forall 'a. ('a -> bool) -> list 'a -> bool`. The grouping of the
list element can determine the whole domain of a local function.

```text
type triple = bool * bool * bool
type generator = bool * (triple -> bool)
val apply_first : list generator -> triple -> bool
let apply_first gs pick =
  let pick g = match g with (_name, f) -> f pick end in
  first (pick) gs
```

The initializer captures the outer triple `pick`. The argument of
`first` is the new function `pick`. Solving for its Core type alone
would also allow `f` to take a pair whose second component is a pair.

If ordinary checking fails and the inferred function lacks a source
key, [`Keys.Context.functionKey?`](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Local/Defs.lean)
can read the later operands with the new name masked. The consumer's
source scheme suggests a grouped arrow. The returned evidence includes
`Shape.Of` for the initializer in the outer scope and `Keys.Supplies`
for the body in the extended scope. The latter identifies the unqualified
name, the exact grouped arrow at that argument and the grouping of
every later operand. `Supplies.grouping` derives the body's grouping.
[The linker](../../../Silmaril/Logic/Lem/Pattern/Linker/Expression/Check.lean)
rechecks both children with the composed hooks and requires the usual
pattern coverage. The search follows applications, parentheses and
blocks. It stops at other binders and needs a known result key.

The [kernel example](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Local/Tests.lean)
proves `apply_first ((tag, f) :: rest) x = f x` for any tag, callback,
tail and triple on both targets. A consistently nested pair also
links. Mixing the two groupings at the captured argument or at either
of two lists sharing the same type parameter fails.

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Linker.Keys.Local.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Pattern.Linker.Keys.Local.Tests
```

#### Recovering captured arguments from a decision

In [Cmm.each_empty](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L315-L320)
both arms of a local function pass the enclosing `X` to a generator.
The file checker knows `X` is a triple. The reader's Core context
alone cannot distinguish it from an explicitly nested pair. Even a
hint for the local function's entire arrow can leave `setgen X`
without enough information for a second elaboration.

When synthesis fails, the [pattern reader](../../../Silmaril/Logic/Lem/Pattern/Source/Matrix/Defs.lean)
can use the operands in the issued decision. A first row that resolves
to a single binder supplies the complete input. For a match or
function, the reader visits the successful branches in order, removes
the applications to selectors and opens the binders in the original
row scopes. For a function, `Recursion.Ranked.narrow` checks that
removing the temporary packed argument reverses a weakening.

[`Matrix.head_compileWith` and `Matrix.body_compile`](../../../Silmaril/Logic/Lem/Pattern/Source/Matrix/Thms.lean)
prove exact recovery of the relocated closed head and the unrelocated
open body respectively, at every row index and for arbitrary fallback
code. `Matrix.boundInput_bind` recovers the initializer at a resolved
binder. These equations need no exhaustiveness hypothesis.

Extraction only proposes children. Acceptance still requires recursive
reading of every original child, the strict hit or coverage condition
and exact comparison of the whole decision, including tests, selectors
and fallback. The first-match and binder theorems above apply unchanged.
Source tuple grouping still requires the file check. The reader cannot
in general recover a scrutinee erased by the compiler.

The [regression](../../../Silmaril/Logic/Lem/Pattern/Source/Matrix/Tests.lean)
uses two different payload types, exercises both arms, and rejects a
missing arm, exchanged arms and an unbound name. An importing client
accepts the triple and rejects the nested pair on both selections.

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Source.Matrix.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Pattern.Source.Matrix.Tests
```

### Recovering an installed step

When exact re-emission fails, a derivation may already contain the
required premises. Import
[`Pattern.Source.Installed`](../../../Silmaril/Logic/Lem/Pattern/Source/Installed.lean).
`installed` recovers the original `Form` at the exact ordered sites of
any strict `Linker.Denotes` derivation. It proves `strict` there and
identifies the implemented value with the direct source meaning after
any faithful model inclusion. Each open child meaning must agree with
its mapped term. The proof uses the winning row and rebuilds an
indexed family of patterns from the alignment of the two lists.

For a required pattern node, `Linker.origin_in` and
`Linker.GovernedExpr.standard` can recover the origin from `Lowers`.
`Pattern.Source.origin` supplies the interpretation above in the
later runtime and a lowering for every child in that world.
`Reconstruction.Expression.lowers_iff` can recover their derivations.
These are existence results. They require no symbol comparison, depth
limit, automatic coverage decision or agreement with the canonical
parent code. They do require the strict rule at the original node.

The [guarded let example](../../../Silmaril/Logic/Lem/Pattern/Source/InstalledTests.lean)
checks `let [x;y] = [false;true] in y` after import. The list pattern
misses on an empty list. The kernel verifies that the standalone proposer
declines the saved body, that the guarded checker justifies that exact
body, and that its recovered source rule returns true.

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Source.Example +Silmaril.Logic.Lem.Pattern.Source.Tests
lake build --wfail +Silmaril.Logic.Lem.Pattern.Source.InstalledTests
lake env leanchecker --fresh Silmaril.Logic.Lem.Pattern.Source.Example
lake env leanchecker --fresh Silmaril.Logic.Lem.Pattern.Source.InstalledTests
```

### Simultaneous pattern declarations in a whole file

The [pinned typechecker](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2409-L2436)
retains a variable map and one initializer for a destructuring definition.
In the [whole-file reader](../../../Silmaril/Logic/Lem/Pattern/Source/Whole/Read.lean)
one installation covers all names introduced by that declaration.

For example, these two files expose three names and two names respectively.

```text
(* base.lem *)
type box = Wrap of bool * bool
let ((left,right) as whole) : bool * bool = (true,false)

(* use.lem *)
open import Base
let Wrap first second = Wrap right left
```

For a Standard plan `a` and an existing `Whole.ReaderAt` named `R`,
use `R.union (Pattern.Source.Whole.standard a R)`. For a larger policy
use `Pattern.Source.Whole.reader a inc hooks R` as the installation
component. Neither changes the expression callback. Only plain value
jobs recognized by `Pattern.Linker.lhs?` are eligible. Named equations,
constrained functions and pattern directives keep their own readers.

The [header](../../../Silmaril/Logic/Lem/Pattern/Source/Whole/Defs.lean)
records the resolved linear pattern, its type, the result
annotation and all fresh exports in scope order. The plan has one
operand, the written body in the preceding namespace with the shared
type parameters and no local value binders. A constructor-headed lhs introduces no lambda around
that body. Even a wildcard with no exports must have a typed initializer.

`Header.Registered` requires a canonical symbol of the right scheme
and the actual inferred grouping at each slot. It reuses the
[linker’s binder keys](../../../Silmaril/Logic/Lem/Pattern/Linker/Keys/Declaration.lean).
An ambiguous product needs a key derived from the initializer and
projected through the source pattern. A pending signature must agree
with the binder. `Header.Registered.after` preserves the evidence in
subsequent files.

Rechecking the annotated initializer supplies a candidate only. The
expression reader must recover the written body at that exact term.
For **every** binder, `original?` compares its projection, transported
through the actual symbol map, with the original saved body at the
canonical key. An inline replacement cannot supply this evidence.
Missing bodies, unsupported comparisons, an unproved match or an
unreadable child stop this reader.

[`Header.Matches.simultaneous`](../../../Silmaril/Logic/Lem/Pattern/Source/Whole/Thms.lean)
uses the active runtime and realization of the child's extension forms.
For every type assignment the written initializer matches in a unique
environment. Each slot comes from its typed occurrence. Every canonical
export still equals its slot after any later extension. For monomorphic
exports `Header.Matches.allowed` connects the occurrences to the [file's name check](lem-coverage.md#variable-names-on-nominal-types-77).
For the shared Combined profile, use `Guarded.realizes` for the
extension hypothesis.

The [two-file test](../../../Silmaril/Logic/Lem/Pattern/Source/Whole/Tests.lean)
proves batch coverage and rejects the other Boolean's projection.
Both targets reject swapping an imported triple with a nested pair
of the same Core type. The
[mixed test](../../../Silmaril/Logic/Lem/Pattern/Source/Whole/MixedTests.lean)
uses the shared [Combined reader](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Guarded.lean)
to prove batch coverage of the ordered match on both targets and
compute its two Boolean results in Lean. An executable regression
also reads a two-file record and vector example.

Pinned Lem accepts all three examples in source mode. Its HOL4 and
Isabelle printers reject the top-level alias and record patterns.
OCaml agrees on the match and on the constructor example after adding
parentheses around `Wrap first second`. The standalone vector example
lacks the OCaml prelude operation `Vector.vector_access`. The proofs
concern the linked runtime. Neither external prover was run.

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Source.Whole.Tests +Silmaril.Logic.Lem.Pattern.Source.Whole.MixedTests
```

#### Matching a file initializer

```lem
let [x] = [true]
let [a;b] = [true;false]
let [f;g] = [(fun x -> x);(fun y -> y)]
```

[`Linker.Hits p u`](../../../Silmaril/Logic/Lem/Pattern/Linker/Declaration/Defs.lean)
requires a relational match of the checked initializer in the preceding
runtime at **every** type assignment. For the exported projections,
`binds_iff_hits` proves this condition necessary and sufficient.
`autoHit` accepts a proof of totality or reuses the [list spine
check](#successful-list-lets). Length alone cannot justify element tests.

For other proofs, implement [`Linker.HitCheck w`](../../../Silmaril/Logic/Lem/Pattern/Linker/Declaration/Check.lean).
Return evidence for the supplied pattern and term, or decline.
`hits_iff_test` lets a client prove the full Boolean test at every
assignment. Pass the same provider to `Pattern.Source.Whole.withHits a inc hooks certify`
and to `Pattern.Source.Whole.reader a inc extendedHooks R (certify := certify)`
where `extendedHooks` is the result of `withHits`. The reader checks
the written operand and each saved projection again. `Original.after`
preserves those equations. [`Linker.project_targets`](../../../Silmaril/Logic/Lem/Pattern/Linker/Declaration/Targets.lean)
identifies each slot in the induced HOL4 and Isabelle/HOL models under
any model-preserving import. Changing the interpretation of an old
symbol can require a fresh proof.

The [tests](../../../Silmaril/Logic/Lem/Pattern/Source/Whole/HitTests.lean)
continue with an importing file and prove both functions are identities.
A monomorphic client proves `let [true;a;b] = [true;false;true]` by
evaluating the full test. Changing the first element to `false` fails.
[Pinned Lem](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2409-L2436) typechecks both `let [x] = [true]` and `let [x] = [true;false]`.
Its OCaml output raises `Match_failure` on the latter. Lean refutes that
match in every model of the list and pattern operations. No default
value is installed on a miss. Neither external prover was run.

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Source.Whole.HitTests
lake env leanchecker --fresh Silmaril.Logic.Lem.Pattern.Source.Whole.HitTests
```

#### Polymorphic pattern exports

Consider the following two files.

```text
(* pair.lem *)
let (f,g) = ((fun x -> x),(fun y -> y))
let a = f ()
let b = f true

(* client.lem *)
import Pair
let c = Pair.g false
```

The [Lem manual, §§7.4–5, 7.8, 7.14 and 7.16–17](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/built-doc/lem-manual.html)
describes the pattern and declaration syntax. The pinned typechecker
[checks the definition](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2484-L2490)
and [assigns the same quantifiers to each name](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1970-L2007).
Its printed environment gives `f` the scheme `∀ α β. α → α` and
`g` the scheme `∀ α β. β → β`. A parameter absent from one binder’s
type is called *phantom*. It remains independently instantiable.

| Name | Scheme | Arguments at the call |
| --- | --- | --- |
| `a` | `∀ γ. unit` | `f [unit, γ]` |
| `b` | `∀ γ. bool` | `f [bool, γ]` |
| `c` | `∀ γ. bool` | `g [γ, bool]` |

[`Linker.inputPlan`](../../../Silmaril/Logic/Lem/Pattern/Linker/Declaration/Check.lean)
uses a complete pattern type when available. Otherwise it solves
constraints from the pattern and initializer together, keeping written
type variables rigid. It uses the solution only as a type hint. The
active hooks recheck the initializer before any binder enters scope.
`Initializer.quantifies` requires distinct parameters occurring in the
complete input type for a polymorphic publication. The empty publication
stays monomorphic. Each projection inherits the same parameters and
the same match, grouping, freshness and saved-body checks.
`Header` defaults to the empty parameter list. The original
`destructure`, `checkBindings` and `read?` accept monomorphic inputs.

For an unsigned declaration applying a global with phantom parameters
directly to a ground argument,
[`AppliedScheme`](../../../Silmaril/Logic/Lem/Elaboration/Code/Application.lean)
records the resolved symbol, the checked argument and the complete
substitution. [`Forwards.instances`](../../../Silmaril/Logic/Lem/Elaboration/Resolve/Instances/Thms.lean)
proves that a type vector gives the checked domain if and only if it
factors uniquely through that substitution. The result type alone
cannot determine the phantom arguments. The scalar hook and reader
use `Basis.includeAt` so the symbol for `()` reduces in the kernel.
`Library.Adapter.importsAt_eq` and `Standard.scalarAdapter` identify
the imports and adapter with the existing carrier transport.

The [kernel tests](../../../Silmaril/Logic/Lem/Pattern/Source/Whole/PolymorphicTests.lean)
certify both file histories, both identity functions and the three
argument vectors. They check the unit and Boolean source values and induced
HOL4 and Isabelle readings. Replacing the phantom variable of `b`
with `bool` preserves the result but fails the saved-body check.
Other controls reject the wrong scheme for `g`, duplicate names,
self-application, a mismatched annotation and overapplication. The
executable tests include forward-reference rejection, nested tuples,
annotations and `val` promises. The paired replay checks the same
sources, the five printed schemes and both printers with pinned Lem.

The direct application rule requires unambiguous tuple grouping and
a ground argument. The optional restricted-name pass for file patterns
requires monomorphic exports.

### Hidden type arguments in assertions

The default reader checks this entire file on both selections.

```lem
let (f,g) = ((fun x -> x),(fun x -> x))
let u = f ()
assert p : f true
```

`u` and `p` use the same scheme for `f`. Their instances are
`[unit, α]` and `[bool, β]`, respectively. The assertion is a schema
in `development.obligations`. It binds one type parameter and no
term inputs. Use `Shallow.namedObligation` to retrieve it.
`development.claims` contains only concrete observations.

[An importing client](../../../Silmaril/Logic/Lem/Pattern/Source/Whole/PhantomTests.lean)
defines `nested = f (g true)` and asserts the same expression. The
outer reference uses `[bool, α]`, the inner one `[β, bool]`. The
reader checks both occurrences independently even for `f (f false)`.
The first two assertions hold at all pointed carriers in the linked
runtime. The last assertion is false. The test proves the same results
for the induced HOL4 and Isabelle sentences.

For closed expressions, [`Phantom.application?`](../../../Silmaril/Logic/Lem/Elaboration/Code/Application.lean)
uses the existing resolution and inference rules. Every remaining type
variable must occur in its own hidden argument position of the typed
tree. The visible types must be ground and have unambiguous grouping.
A reservation or an active hook at any node prevents this route from
taking over. It handles global references, Boolean literals, applications,
parentheses and blocks. The direct rule still handles `f ()`. Mixed
nested calls requiring a literal hook, an annotation, class resolution
or local binders are outside this joint rule.

The [instance theorems](../../../Silmaril/Logic/Lem/Elaboration/Resolve/Phantom/Thms.lean)
use the solution of the joint constraints and the ordered hidden slots
of the actual term. Every well-typed resolution of the same source
arises from exactly one substitution. Each substitution gives back its
full argument vector, and evaluation agrees at those arguments in
every model. Given an exact match between the lexical claim and
`Phantom.claim?`, `Phantom.claim_holds_iff` equates linked satisfaction
with satisfaction of all typed resolutions in the restricted model.
The result does not require parametricity.

A test model of a fresh Boolean function negates its input when the
hidden carrier has more than one element. Two calls cancel when
both use the same carrier. They do not cancel at `Unit` and `Bool`.
The paired replay also checks the original sources, rejected applications,
the inferred schemes and all three printed assertions in order. External
prover acceptance of the generated files is unverified.

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Source.Whole.PolymorphicTests \
  +Silmaril.Logic.Lem.Pattern.Source.Whole.PhantomTests
lake env leanchecker --fresh Silmaril.Logic.Lem.Pattern.Source.Whole.PolymorphicTests
lake env leanchecker --fresh Silmaril.Logic.Lem.Pattern.Source.Whole.PhantomTests
python3 -B tests/lem/paired_source.py /path/to/lem
```

### Registered String and Set pattern families

The pinned [String declaration](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/string.lem#L144)
is exhaustive. The [Set declaration](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/set.lem#L220)
is inexhaustive. Standard publishes the family in the namespace and
leaves the runtime world unchanged. Neither directive contains an
expression operand.

For a prepared Standard policy `p` included in the active rules by
`inc`, add the [installation reader](../../../Silmaril/Logic/Lem/Pattern/Source/Whole/Families/Read.lean)
to the existing bundle. Keep the enclosing expression hooks.

```lean
bundle.union (Reconstruction.Whole.Bundle.ofInstall
  (Pattern.Source.Whole.Families.reader p inc))
```

The reader checks the actual identity extension, exact metadata,
family spelling and flag, the existing library checks on the preceding
definitions, and registration of the written names in the resulting
scope. Set also requires the mathematical collection supply.
[`Header.bindings`](../../../Silmaril/Logic/Lem/Pattern/Source/Whole/Families/Thms.lean)
recovers the lexical keys, complete schemes and availability of saved
bodies for both constructors and the case function.

`Registered.meaning` applies again in a later world with the same
rules and carriers when the two names resolve to the family there.
It gives both specialized heads of the actual Standard resolver at
every lexical type arity. An empty byte list or a first byte and tail
accounts for every string. The two string views have coverage routes.
The set views have none. They recognize exactly the empty set and
singletons at any element type. Both tests fail on every other set,
including infinite sets.

`Cases.Inverse.matches_empty` preserves the input environment.
`matches_more` passes the exact payload to an arbitrary subpattern
and retains all of its bindings. `miss` is independent of the selector
default. These laws use the primitive inclusions in the preceding
world. A printer token or a live scheme gives no equation for an
arbitrary named eliminator. For the specific parsed String equations,
see [`Strings.Source.case_eq` and `pattern_agreement`](../../../Silmaril/Logic/Lem/Library/Strings/Source/Thms.lean).

The [kernel tests](../../../Silmaril/Logic/Lem/Pattern/Source/Whole/Families/Tests.lean)
read both directives with reduced imports for both target selections.
For String, all seven jobs of that two-file example pass the Standard
whole-file reader. `reportLinked_all` gives a certificate for the
complete history, including both saved conversion bodies and the
written `empty_string` initializer. The final symbol check also
proves that `toCharList` and `toString` realize their byte-list
interpretations. The Set check here concerns the registration only.
Changing the flag, order, eliminator, owner, publication, transition
or Set support must fail the registration check.

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Pattern.Source.Whole.Families.Tests
```

## Explicit partial matches

Standard and the standalone pattern linker require coverage for explicit matches.
For a **nonempty match with a scrutinee**, clients may instead choose a
total logical interpretation. Import
[`Pattern.Partial.Standard`](../../../Silmaril/Logic/Lem/Pattern/Partial/Standard.lean),
prepare the complete batch as usual, then pass `p.pointRules`, `p.types`
and `p.pointHooks` to `Elaboration.linkSourcesWith`. The same hooks work
with `linkAfter` and `Shallow.Parsed.link`. Use `p.pointAdapter` to compose
with further components. The policy is fixed before linking.

* The first matching source arm wins. Every arm must resolve and its
  body must check, even if an earlier arm always wins. Successful
  coverage still selects the ordinary compiled term.
* If no arm matches, the result is the designated point of the
  instantiated Core result type. The existing empty-list selector
  supplies this value. A failed static coverage check alone does
  not imply a runtime miss. `Decision.run` reports `none` on an
  actual miss and `some y` on a hit, even when `y` equals the point.
* This choice does not specify native exceptions, evaluation order,
  or the value of an external `ARB` or `undefined`. The extra rule
  does not admit partial parameter patterns, destructuring jobs,
  monadic binds or recursive equations. Recursive declarations still
  require the recursion component's evidence.

[`Prepared.pointOrigin`](../../../Silmaril/Logic/Lem/Pattern/Partial/Policy.lean)
recovers both kinds of explicit match in this combined policy. It
retains the preceding world, the map to the final world and every
child derivation. `Aligned.winner` identifies the original row at the
winning index. `SameScope.eval_mapped` preserves its interpretation.
Further policy unions need their own ownership proof.

[`guardedMatch`](../../../Silmaril/Logic/Lem/Pattern/Partial/Image.lean)
characterizes membership in a guarded singleton image by the winning
row. Only inputs in the domain that bind the generator and satisfy
the guard need a hit. `guardedImage` permits arbitrary projection
values everywhere else. Neither theorem assumes an evaluation order
or infers safety from the presence of a guard.

The [target laws](../../../Silmaril/Logic/Lem/Pattern/Partial/Targets.lean)
reflect this value including the chosen completion. HOL4 needs standard
carriers and agreement on the variables and global instances used by
the translated term. Isabelle/HOL uses a fitting frame, its induced
model and related variables. On the defined domain
[`Returns.onDomain`](../../../Silmaril/Logic/Lem/Pattern/Partial/Thms.lean)
eliminates the completion. No agreement about foreign implementations
or emitted syntax follows from a source type signature.

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Partial.Policy +Silmaril.Logic.Lem.Pattern.Partial.Targets \
  +Silmaril.Logic.Lem.Pattern.Partial.Image +Silmaril.Logic.Lem.Pattern.Partial.Tests
```

### Refutable function parameters

The [original `test81`][expsPair] takes one pair.

```text
let test81 (x, []) = x
```

The default and explicit-match policies reject it. To opt in for
patterned lambdas, pass `p.parameterRules`, `p.types` and
`p.parameterHooks` to the same linker. Use `p.parameterOver inc prior`
or `p.pointOver inc prior` when the prior adapter already extends
Standard on the prepared carriers. The inclusion `inc` identifies the
Standard basis. These two extensions are independent. The parameter
hook needs a type proposal. It leaves `function` rows, explicit
matches and recursive admission to the other rules.

[`Parameter.curried_iff`](../../../Silmaril/Logic/Lem/Pattern/Partial/Parameter/Thms.lean)
uses the original number and order of arguments, including any
product-valued arguments. At a saturated application the winning row
gives the value. Only a miss takes the point of the result type.
Tuple grouping, binder linearity and the body are checked in both
cases. `Prepared.parameterOrigin` inverts the combined rule when the
first binder is non-simple. For other rule unions,
`Parameter.origin` additionally requires that the prior policy governs
this lambda. An ordinary simple prefix can have its own lowering.

The [kernel examples](../../../Silmaril/Logic/Lem/Pattern/Partial/Exps.lean)
link the original bindings with reduced imports on both selections.
The natural numeral is 2 by the [Standard installation
law](../../../Silmaril/Logic/Lem/Library/Standard/Numeral/Thms.lean).
For any two pointed carriers, the second function returns `x` on
`(x, [])`. The optional model returns the first carrier's point on
`(x, y :: ys)`. Both induced readings of the saved bodies agree with
these functions. With the shared mathematical supplements, intact
Exps links on both selections with the parameter opt-in. Strict
matching reaches line 114 and rejects it.

The pinned printers give the empty-list equation. The
[OCaml replay](../../../tests/lem/partial_ppc.py) checks that intact
Exps raises `Match_failure` during initialization at `test40`.
It compares the two generated declarations with those from an
isolated source slice and runs the latter. There the nonempty-list
application raises `Match_failure`. The logical point assigns a value
on an input left unspecified by the equation. It makes no claim
about OCaml failure or either native prover's choice of value.

### Ordered rows in a partial `function`

Use `p.functionRules` and `p.functionHooks` to allow a miss in a
nonempty `function` expression. The strict, explicit-match and
parameter policies still require coverage for these rows. For a
client that also needs a point for explicit matches, compose the
two rules on the same prepared carriers.

```lean
let inc := Pattern.Partial.component p.patterns p.rules p.types
let hooks := (p.functionOver inc p.pointAdapter).hooks
let development ← Elaboration.linkFilesWith _ _ hooks files
```

A function takes one argument, including when the pattern is a
tuple. [`Prepared.functionOrigin`](../../../Silmaril/Logic/Lem/Pattern/Partial/Policy.lean)
recovers the checked rows, their lexical body obligations and the
world extension from a lowering at `p.functionRules`. The
[rule](../../../Silmaril/Logic/Lem/Pattern/Partial/Function/Defs.lean)
requires `Returns` at every type assignment, environment and input.
The first matching row supplies the value. If there is no match, the
value is the point of the instantiated result type. If coverage
succeeds the checker uses the usual exhaustive compilation.
[`Function.origin`](../../../Silmaril/Logic/Lem/Pattern/Partial/Function/Thms.lean)
requires that the prior policy governs the source node.
`governedPoint` and `governedParameter` preserve that premise.

An unsigned match or function can have a polymorphic type even
with ground annotations. This also applies to a definition with
no outer formals headed by a local function with a patterned
argument. The local uses still share a single type. The [mixed collector](../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/Mixed.lean)
visits the local initializer in the outer scope and each arm in
its own extended scope. All list elements constrain the same item
type, including when a later element fixes that type. Ordinary and
mixed proposals use the same generalization rule.
[`Table.generalize_iff`](../../../Silmaril/Logic/Lem/Pattern/Linker/Constraints/Thms.lean)
proves that this rule succeeds exactly when the collected equations
have a solution and agreement on the entire exported type implies
agreement at every allocated slot. `Solution.visible_iff` gives the
determination criterion for arbitrary unifiers and fixed enclosing
parameters. `Table.generalize_instances` characterizes the scheme's
instances.
[`Proposed.ground_binding`](../../../Silmaril/Logic/Lem/Elaboration/Thms.lean)
gives unambiguous grouping of the proposed type and formation of
every written annotation with no type or length parameters. The proposal alone never admits the declaration. The
linker checks the original body, grouping and instance uses.

The [examples](../../../Silmaril/Logic/Lem/Pattern/Partial/Function/Tests.lean)
prove singleton priority, a later hit and an empty-list miss for
every pointed carrier. They also link and evaluate six unsigned
bindings from [Basic_exprs](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_exprs.lem#L28-L61)
on both selections with reduced imports. `test11` returns 1 on
`[1]`. The chosen points give 0 on a miss and empty lists at
`test24` and `test25`. The local functions in `test31`, `test32`
and `test63` return 1.

An application shares one fresh domain between the function and
the argument. In [Pats3.test36](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats3.lem#L217),
`let f [x] = x+x in f [(3:nat)]`, the argument fixes the domain
of the local `f` at `list nat`. The checker sees the original
refutable lambda. Only the parameter opt-in permits it. Both
selections give 6. With two elements the chosen result is 0.
The polymorphic singleton projection in the same tests has kernel
equations for all input lists, including both forms of miss.

The pinned type checker accepts Basic_exprs. OCaml assigns two
independent argument types to `test32` and raises `Match_failure`
on the misses. Both prover printers reject the shadowing in
`test32` during `remove_let, remove_fun`. On a slice with the
other five bindings they leave the three incomplete cases in the
output. No printer agreement on a missing case is assumed.

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Partial.Function.Tests \
  +Silmaril.Logic.Lem.Pattern.Partial.Policy +Silmaril.Logic.Lem.Pattern.Linker.Constraints.Thms
```

### Reading completed matches across imports

[`Pattern.Source.Completion.Listed.reader`](../../../Silmaril/Logic/Lem/Pattern/Source/Completion/Listed.lean)
uses one Whole alignment for a linked history. For a policy permitting
partial matches throughout a batch of parsed files, use

```lean
let R := Pattern.Source.Completion.Listed.reader p inc
  (files.map Surface.File.filename) B.install hooks grant none
R.readBuild? build rfl rfl
```

`inc` embeds the prepared Standard rules in the active policy.
The [ordinary guarded reader](lem-positive-tests.md#reading-a-completed-body)
runs first in the world and namespace of each job. For an optional
match, lambda or function, `grant` must supply inclusion of that
specific completion rule. A refutable `do` instead needs the actual
point symbol in the policy basis, disabled above by `none`.
Installation selectors and their laws pass through `B.install`
unchanged. The reader compares the proposed term with the issued
term and reads the original children, including shadowed arms.

The optional tag keeps the full lexical filename.
`Listed.Tag.issuing` identifies it from the source node.
`Listed.Tag.permitted` proves membership in the supplied list
and agreement at both ends of every immediate operand and pattern
span, including later arms. Each nested optional node is checked
separately. Like Lem locations, these filenames follow preprocessor
line directives. The check does not authenticate the physical file.
Unlisted files retain strict reading. `Listed.licensed` and
`Listed.realizes` lift the existing lowering and denotation laws.
A completed match still uses first-hit bindings and the declared
point on a miss. Reading it supplies no exhaustiveness proof.

The [three-file test](../../../Silmaril/Logic/Lem/Pattern/Source/Completion/ListedTests.lean)
proves that one `readBuild?` succeeds on each target, with two
imported matches and an unlisted ordinary root. Removing an import
from the list or changing the lexical file in a later arm makes
the reading fail.

### Two PPC source slices

[`MachineDefUtils.set_option_map`][ppcImage] uses a partial projection
inside a guarded set comprehension. In
[`OptionMap`](../../../Silmaril/Logic/Lem/Pattern/Partial/OptionMap/Defs.lean)
the local `guide` proposes a polymorphic signature for the unsigned
two-argument set comprehension with matches in its element and guard.
It supplies no lowering or coverage evidence. Both matches are checked
in the original expression.
The imported `Maybe` declaration supplies the actual constructors.
`repr` identifies their allocated carrier with Lean's `Option`. The
set carrier represents arbitrary Boolean predicates under
`Standard.fullPredicates`. This two-parameter Core scheme has no
ordering dictionary. The OCaml comparison supplies `Int.compare`
for the finite integer sets.

[`OptionMap.mem`](../../../Silmaril/Logic/Lem/Pattern/Partial/OptionMap/Thms.lean)
proves that `y` belongs to the linked result exactly when some input
member `x` satisfies `f x = some y`. Both occurrences of `f x` denote
the same value. The guard rejects `Nothing`, so the completion of the
projection contributes no element. `image_eq` compares this result with
any guarded projection selecting those payloads, even on infinite inputs.
`fold_eq` compares with insertion into an initially empty set
given a list enumerating exactly the input members. It only requires
the projection to return the payload on visited `Just` inputs.

[`MachineDefValue.unop` and `binop`][ppcOps] have no such guard.
[`MachineValue`](../../../Silmaril/Logic/Lem/Pattern/Partial/MachineValue/Defs.lean)
links the original types, `intToV` and both selectors at their inferred
schemes. `word_carrier` identifies `word` with `BitVec 32`.
[`unop_concrete` and `binop_concrete`](../../../Silmaril/Logic/Lem/Pattern/Partial/MachineValue/Thms.lean)
apply any word operation to the payloads in source order. The second law
quantifies over the unused polymorphic tag. An input outside the range
of `intToV` takes the designated point in this interpretation.
`misses_exist` exhibits distinct misses of the outer and inner
constructor tests. The commented-out arms are inactive.

The same batch checks [`is_determined` and `subst_var`][ppcSubst]
with the original `Map.member` definition and the lookup, domain and
set membership imports of `Standard.mathematical`. Here the solution
carrier is a table from natural numbers to optional machine values.
`determined_iff` partitions **all** inputs into rigid values and
the range of the exported, injective `Flexible` constructor.
`subst_determined` fixes rigid values. `subst_flexible` returns the
binding if present and the original variable otherwise. The domain
test and lookup use the same table entry, so the inner `Just` arm
cannot miss. The [proof](../../../Silmaril/Proofs/Logic/Lem/Pattern/Partial/MachineValue.lean)
allows any fallback in that projected branch. There is no recursive
substitution or finiteness condition. Interpreting the table as a
native HOL4 finite map requires finite support.

For a monomorphic constructor, the [identifier checker](../../../Silmaril/Logic/Lem/Elaboration/Expression/Check.lean)
and [pattern hint](../../../Silmaril/Logic/Lem/Pattern/Linker/Scope/Defs.lean)
use the same empty type substitution. This lets the kernel reduce the
casts in a curried constructor application and a product scrutinee.
`Elaboration.constructorArgs_eq` and `rigidArgs_eq` prove equality
of the instance vectors. The identifier change requires a constructor
lookup at the very key obtained by resolving the source path.

Both slices use reduced imports and a local `Pervasives_extra`
re-export. [The PPC theorems](../../../Silmaril/Logic/Lem/Pattern/Partial/PPC.lean)
check rejection of each batch under the ordinary policy and read the
named definitions on either selection.
[`Shallow.Value.saved`](../../../Silmaril/Logic/Lem/Shallow/Targets.lean)
retrieves the installed body at the exported scheme. `readHOL4_eq` uses a fresh
ground definition with global slots bound to the linked runtime.
`readIsabelle_eq` uses the induced frame and converts the result back
to the source carriers. Thus the equations hold for the entire functions
at each assignment of pointed carriers.

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Partial.PPC
python3 -B tests/lem/partial_ppc.py
```

The [optional replay](../../../tests/lem/partial_ppc.py) compares the
selected bytes with the pin, then builds the original dependencies and
the selected value declarations. HOL4 prints a comprehension and
incomplete cases. Isabelle prints a finite-set fold and equations on
concrete operands. Both print a map domain test before the projection.
The replay inspects these forms and runs OCaml on 256 filters, 1,296 guarded images,
seven unary inputs, 49 ordered pairs and 100 substitutions. It
observes `Match_failure` on uncovered machine inputs. These finite
observations do not prove correspondence with the emitted HOL code.
In particular, the mathematical fold law does not specify a native
fold on an infinite set.

### Checking the PPC equations with other imports

[`Partial.Linked.check?`](../../../Silmaril/Logic/Lem/Pattern/Partial/Linked/Defs.lean)
requires a public export at the canonical key and scheme, a saved body
and a typed comparison after head beta contraction. A failed comparison
is inconclusive. A successful one equates the two bodies under every
interpretation of their shared symbols. `Checked.value` and
`Checked.targets` then transport the function across the equality of
the initial and final carrier tables. This also works with additional
policies that can intercept declarations. The check establishes the
meaning of the actual body. Its source provenance comes from the link.

* [`Image.verify?`](../../../Silmaril/Logic/Lem/Pattern/Partial/Linked/Thms.lean)
  uses the prepared Maybe branches, nominal set codec and full
  quantifier. `Image.mem` characterizes membership by an input mapped
  to the allocated `Just` introduction. No finiteness assumption is needed.
* [`Machine.verify?`](../../../Silmaril/Logic/Lem/Pattern/Partial/Linked/Machine/Defs.lean)
  checks `intToV`, `unop`, `binop` and `is_determined`.
  The [laws](../../../Silmaril/Logic/Lem/Pattern/Partial/Linked/Machine/Thms.lean)
  classify inputs by the nested pattern introductions. On a hit the
  result applies the named RHS constructors to the operation's result
  in source order. For arbitrary extra policies these laws keep the
  pattern introduction and named constructor interpretations separate.
  Identifying them needs constructor agreement. The reduced batch above
  proves that identification.
* [`Substitution.verify?`](../../../Silmaril/Logic/Lem/Pattern/Partial/Linked/Substitution/Defs.lean)
  uses the actual closed dictionary applications at `Map.member` and
  `Map.lookup`. It checks the whole body, including repeated lookup.
  [`rigid_eq` and `flex_eq`](../../../Silmaril/Logic/Lem/Pattern/Partial/Linked/Substitution/Thms.lean)
  fix determined values and give one-step substitution on a
  non-determined flexible input. For the latter, membership must
  agree with presence at that key. Only a present entry needs a
  lookup equation at the allocated `Just` branch. A body comparison
  by itself does not discharge these map interpretation hypotheses.

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern.Partial.Exps \
  +Silmaril.Logic.Lem.Pattern.Partial.Linked.Tests
python3 -B tests/lem/partial_ppc.py --linked
```

The [kernel regression](../../../Silmaril/Logic/Lem/Pattern/Partial/Linked/Tests.lean)
checks the six bodies on reduced imports and rejects an empty image
at the correct name and scheme. The compiled checker uses
[the qualified image and filter certificates](lem-sugar.md#ppc-utils)
alongside the five Value comparisons. It uses the 28 intact library
dependencies, the shared [supplements](../../../tests/lem/standard/Supplements.lean)
and intact BitwiseCompatibility, MachineDefFreshIds and MachineDefUtils.
MachineDefValue remains a slice. The run neither evaluates mathematical
supplies nor kernel-reduces the large links. Keep it
separate from the [intact example checkpoint](lem-words.md#whole-example-checkpoint).
The pinned HOL4 compiler rejects intact MachineDefValue at `lxor`.

## Reference and limits

The reference is [Lem at `3802cb04b53d5f1096a464e51ecbfb2a750a7ccd`][lem].
The [grammar][grammar], [Ott typing rules][ott] and [type checker][tc] specify
pattern forms, disjoint binding domains, shadowing and vector lengths.
The compiler [takes the first surviving row][first], [splits numeric
offsets][offset] and [handles missing rows][failure].

Upstream [HOL4 and Isabelle profiles][profiles] allow nonexhaustive matches
and restrict directly emitted forms, including aliases, records and vectors.
Explicit undefined expressions print as [`ARB`][hol], [`undefined`][isa]
or [`failwith`][ocaml]. The backends can also leave an incomplete match in
the output. A [`pattern_match` declaration][metadata] can mark a family
exhaustive and name an eliminator. Such metadata supplies neither a
`View.law` nor a `Covers` proof here.

The matching relation is specified on resolved shapes. The choice of
constructor identities, record keys, literal
meanings, widths and the semantics of the body callback remain client
obligations. The pattern resolver checks expected types without inferring schemes
or solving symbolic lengths. General overloaded numeric patterns, a
complete coverage algorithm and a general correspondence with the external
Lem translator remain open. See the separate [recursion](lem-recursion.md)
and [target transfer](lem-targets.md) developments.

## Verification

```sh
lake build --wfail +Silmaril.Logic.Lem.Pattern +Silmaril.Logic.Lem.Pattern.Tests
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Pattern +Silmaril.Logic.Lem.Pattern.Tests'
lake env leanchecker --fresh Silmaril.Logic.Lem.Pattern
lake env leanchecker --fresh Silmaril.Logic.Lem.Pattern.Tests
bash tests/lem/patterns.sh
```

The [optional comparison](../../../tests/lem/patterns.sh) requires Git,
OCaml, ocamlbuild, ocamlfind and Zarith. It fetches the pin into a temporary
directory and builds the upstream translator and OCaml library. It compares
two matches on `Empty` and 128 tagged inputs, observing OCaml
`Match_failure` as a miss. It also compares the three simultaneous bindings through the standard
linker, three results from the sibling checker and all eight inputs
to the two-argument clause example. The pinned OCaml
backend emits duplicate bindings for repeated `and pick` clauses. OCaml
rejects that output, so this case uses the equivalent explicit match on
the packed parameters. The comparison checks that HOL4 and Isabelle
files were generated from the original definitions. It does not execute either prover. The [Lean regressions](../../../Silmaril/Logic/Lem/Pattern/Tests.lean)
also exercise rejected inputs, partial records, ordering and vector segments.

A kernel-checked [triple example](../../../Silmaril/Logic/Lem/Pattern/Linker/TupleTests.lean)
binds three names in a file and matches the reconstructed triple. Both
rows match and would return different Booleans. The first row wins.
The [shallow client](lem-shallow.md) in that example also exports
`applyMiddle` and proves `applyMiddle f (x,y,z) = f y` for arbitrary
pointed carriers of the three components and the result.

The [ordering replay](../../../tests/lem/PatternTuples.lean) uses
`Standard.linkSources` with the complete pinned `Bool.lem` and selected
[Basic_classes][comparisons] declarations. It includes the original
ordering datatype, backend directives, `genericCompare`, and the
`Ord` and `SetType` instances for pairs through sextuples. The client
defines `Ord bool` using `boolCompare`. For each target there are
22 Boolean and nine ordering assertions plus 98 client checks.

| Client checks | What they exercise |
| --- | --- |
| 3 | Priority, equality and fallback in `genericCompare` |
| 45 | Equality and the first difference at each tuple position in both directions, with subsequent differences reversed |
| 50 | Imported `compare` and both outcomes of `<`, `<=`, `>` and `>=` at each arity |

The same 98 assertions run against the complete upstream OCaml library.
The replay also requires the pinned type checker and both standard
policies to reject the same seven conflicting tuple examples, including
a qualified definition and a simultaneous binding.
The selected Silmaril input excludes equality and the undefined comparison
defaults. The `SetType` method is inactive on the two prover targets.
Core erases a flat tuple and its right-associated encoding to the same
product type. Agreement on these comparisons does not establish which
instance will be selected when flat and nested instances give different answers.

The [option and sum replay](../../../tests/lem/PatternComparisons.lean)
selects the two original unsigned comparisons, their datatypes, target
directives and `SetType` instances. It checks the four original
[Either matches][eiPatterns] with a partially determined scrutinee.
A separately linked client requires the two exact heterogeneous schemes.
Its 27 assertions compare every pair of Boolean options and sums,
reversing the order for the right payload, and two pairs with different
payload types. The same client runs against the complete pinned OCaml
library. The Silmaril slices import only Bool and Basic_classes. They
exclude the full predicate model, equality instances and other definitions
in Maybe and Either.

The [offset replay](../../../tests/lem/PatternOffsets.lean) selects the six
original [`nat`][natTests] and [`natural`][naturalTests] assertions.
Its Lean client supplies equality by mutual inequality on naturals and
by recursive comparison of byte codes on strings. The OCaml replay uses
the original library instances. The Lean client imports selected scalar
declarations and runs all six assertions without modifying their text.

The [grouping replay](../../../tests/lem/PatternKeys.lean) links two signed
values before checking the client with `Standard.linkAfter`. It compares
ten observations and fourteen type errors. The OCaml input concatenates
the value and client declarations in that order. The `--results`
replay keeps the two files separate on both systems. It compares
24 observations and 22 type errors with distinct pair and triple
instances, signed and unsigned definitions, nullary constructors,
shadowing, nested initializers and ordered rows. Both Standard targets
also evaluate five vector assertions and reject five conflicts about
element grouping. The pinned [vector checker][vectorRows] compares
those types. The vector fixtures are outside the OCaml comparison.

The `--inferred` replay keeps three source files. A module alias
and `include` expose unsigned polymorphic functions, matches and
simultaneous bindings. It checks 16 observations against pinned OCaml
and 16 paired conflicts against the pinned type checker. The kernel
regressions check both versions of the `Producer.p` example and
derive `Shape.InferredOrigin` for its retained pair key.

The `--members` replay checks 36 more paired programs through an
import, module alias and include. It covers both spellings of fields,
nested constructors, substitution, shadowing and reexported projections.
It also rejects 16 invalid constructions and updates in files without
any use of the result, including a function field with the wrong domain.
The original Isabelle emitter cannot print a record pattern on a file
binding. The replay uses a one-arm match there. Both internal targets
also check the separate file binding and all its clients.

[fieldRules]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1168-L1176
[genericKeys]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L198-L204
[tupleRows]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1107-L1115
[vectorRows]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1124-L1148
[as3]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats-demo.lem#L27-L30
[functionRows]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1255-L1269
[matchRows]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1317-L1341
[chars]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/lexer.mll#L169-L170
[curry]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/tuple.lem#L48-L56
[digits]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num_extra.lem#L27-L60
[mbCompare]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L60-L69
[cc3]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats-demo.lem#L49-L63
[c3]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/pats3.lem#L164-L171
[typexpr]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ocaml_light/caml_typedef.lem#L45-L51
[eiCompare]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/either.lem#L59-L69
[eiPatterns]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/either.lem#L79-L82
[lem]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
[ppcImage]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefUtils.lem#L37-L39
[ppcOps]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefValue.lem#L88-L104
[ppcSubst]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefValue.lem#L170-L186
[comparisons]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L86-L489
[tuples]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L968-L999
[grammar]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L342-L389
[ott]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/language/lem.ott#L1890-L1976
[bindings]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1636-L1712
[tc]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1016-L1183
[first]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/patterns.ml#L404-L456
[offset]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/patterns.ml#L1049-L1145
[natural]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L123-L128
[natTests]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L1779-L1801
[naturalTests]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L1832-L1854
[failure]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/patterns.ml#L1610-L1648
[profiles]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/patterns.ml#L1957-L2046
[hol]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L1183
[isa]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L950
[ocaml]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend.ml#L864
[metadata]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3003-L3033

[expsLet]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/exps.lem#L53
[expsPair]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/exps.lem#L114
