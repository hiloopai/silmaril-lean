# Lem directives and typed expansion

## Linking files

[Hooks](../../../Silmaril/Logic/Lem/Directives/Linker/Hooks.lean) ·
[Source rules](../../../Silmaril/Logic/Lem/Directives/Linker/Declaration.lean) ·
[Policy](../../../Silmaril/Logic/Lem/Directives/Linker/Defs.lean) ·
[Proofs](../../../Silmaril/Logic/Lem/Directives/Linker/Thms.lean) ·
[Tests](../../../Silmaril/Logic/Lem/Directives/Linker/Tests.lean)

Use the `Directives.Linker` adapter with the
[common file linker](lem-elaboration.md). This example uses the namespace
`Silmaril.Logic.Lem` and `open Elaboration Directives.Linker`.

```lean
def exampleSources : Sources :=
  [("use.lem", "open import Base assert first : keep true false"),
   ("base.lem", "let inline keep x y = x")]

def checkedSources :=
  linkSourcesWith (rules .hol) Core.TypeModel.unit (adapter .hol Core.TypeModel.unit).hooks
    exampleSources
```

The selected backend is fixed by the policy. The common scheduler handles
source imports and nested modules. Use `linkAfter` with a checked development
to reuse its interfaces and typed bodies. `Adapter.combine` takes two
adapters at the same target. For custom shared policies, `hooks` takes an
`Elaboration.Component` with `Rules.Included` and declaration-step evidence.
Preserve the component's `reserved` test so
joint inference dispatches marked references to the hook. An earlier hook
can claim a form by returning a result, including a diagnostic.

| Source form | Effect for the selected backend |
| --- | --- |
| Specification with ASCII spelling | Check the signature with `SpecifiesIn`. Publish the spelling on every target and retain the pending signature. |
| Rename, ASCII, message, termination, flag | Resolve the component and canonical key, then preserve the semantic frame. Only unrestricted ASCII directives introduce a source alias. A flag has no effect. Query `presentation` on a visible or exported namespace. |
| Inline or unrestricted transformation | Curry the formals around the annotated body in order. Check binder uniqueness, constructor conflicts and arity. A fresh identity discharges its pending signature or uses inferred types. A local ASCII spelling can discharge the original specification. |
| Pure function representation for a pending local specification | Check the original RHS at the promised scheme. Publish the primary, save its expansion and lock the slot. |
| Pure function representation for a pending numeric family | Check the original RHS symbolically and install the canonical family for all admissible sizes. |
| Representation of an existing value or overriding inline | Require the complete scheme. Check the original expression in the declaration's scope. A specific representation locks its slot. A successful equation check permits replacement while preserving the symbol and model. |
| Infix name | Accept zero formals and require a checked interpretation for the exact backend token, followed by the same equation check. |
| Source type representation | Check both saturated types with `TypeIn` under the same distinct rigid parameters. Require the same intrinsic type. |

### Defining a value with its representations

```lem
val f : bool -> bool
declare hol target_rep function f x = x
declare isabelle target_rep function f x = x
assert p : f true
```

The [manual][term-manual] and [checker][term-source] allow a representation
to supply an implementation. Here stock Lem emits `T` and `True` for
`p`. Changing just the Isabelle RHS to `false` gives `T` and `False`.
Both batches pass strict paired source checking.

[`replacementKey`](../../../Silmaril/Logic/Lem/Directives/Linker/Plan.lean)
resolves the spelling, including ASCII aliases. `TemplateAt.fromSpec`
requires an unlocked slot, a preceding ordinary `val` and its pending
canonical key in the same block. The entire RHS must be free of backend
quotations, including in type annotations. The linker checks the curried
expression in the preceding world using the frozen signature and tuple
grouping. The body can take zero or more explicit arguments and return
a function. A live symbol still needs the equation check below.

As in the [pinned checker][term-source], each explicit name binds the
next argument of the declared type. For example, prepend `type token = | X`
and replace both `f x = x` clauses by `f X = X`. The operand then
refers to the local Boolean `X`. The constructor remains visible.
[`representationKeys`](../../../Silmaril/Logic/Lem/Directives/Linker/Hooks.lean)
opens only the declared prefix, retaining the domain tuple keys.
Ordinary bindings and patterns inside the operand use their usual rules.
Duplicate names and excess arguments fail.

Given a Standard link and a function replacement job publishing
`{values := [x]}`, [`Linked.definesPromise`](../../../Silmaril/Logic/Lem/Standard/Thms.lean)
recovers the preceding specification, the lowering of the original curried
RHS and the final symbol's equation at every type assignment in the
designated runtime. With an operand tree, `Whole.fresh_value` identifies
the written RHS with the new symbol applied to its declared prefix in
the definitional expansion of any model satisfying the data, list and
chosen expression rules. See the [reader and its limits](#original-directive-operands-in-a-whole-development).

Run [`python3 -B tests/lem/paired_source.py`](../../../tests/lem/paired_source.py)
to compare the [original cases](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/PromiseTests.lean)
in four stock input-only modes and inspect the printed assertions.
This does not run external prover kernels. The local rule declines
representations in another block. A single
Standard selection skips inactive bodies, including faulty ones that
stock may reject. The paired check requires both active installations.

### Size-polymorphic function representations

```lem
val f : forall ''n. vector bool ''n -> bool
declare hol target_rep function f v = true
declare isabelle target_rep function f v = true
assert p : f [|true|]
```

Both selections implement `f` at **every** width, including zero.
Stock prints `T` and `True` for the given use. Replacing the body by
`v.[0]` needs a bound such as `''n >= 1` in Silmaril. Stock accepts
some unsafe indices and even inconsistent ranges at these sites.

The [symbolic operand checker](../../../Silmaril/Logic/Lem/Directives/Linker/Sized/Defs.lean)
opens the same ordered names for active and excluded alternatives.
The active rule requires a fresh canonical key in the current block,
an unlocked slot, a pending specification with no class dictionaries,
an inhabited range, unambiguous tuple grouping and a quotation-free
operand in the supported numeric fragment. It uses the frozen type
namespace and the directive's lexical value scope. The witness lets
the checker propose a typing. `Numeric.Source.Meaning.admits_iff`
relates the domain of the checked family to **all** written constraints.

* For a Standard job publishing `{families := [x]}`,
  [`Sized.linked`](../../../Silmaril/Logic/Lem/Directives/Linker/Sized/Thms.lean)
  recovers the installation, the definition and the suffix. Use
  `Definition.later` to follow that suffix. `Definition.computes`
  proves the equation of the exported family and the original operand
  trees at every permitted size, type assignment and argument.
* `Definition.equations_iff` characterizes the same source computation
  in the reduct of one target model. Use `Development.Target.hol`,
  `.hol4 V` or `.isabelle`. Supply the lexical and output inclusions,
  the vector carriers, data and vector laws and agreement on inserted
  terms (`Meaning.Varying.payloads`). These include numeral payloads
  and any inserted logical primitives. The equations are additional hypotheses
  in arbitrary models. The ordinary compiler's finite equation list
  does not enumerate the primitive family.
* [`Definition.runtime_equations`](../../../Silmaril/Logic/Lem/Directives/Linker/Sized/Runtime.lean)
  discharges those equations simultaneously. Use the actual step,
  suffix and incoming vector operations. The target model must reduce
  to the final runtime. The internal HOL and induced HOL4 models use
  that table directly. `ToIsabelle.expand` supplies the Isabelle model.
* `Numeric.Source.Whole.reader` covers the specification and selected
  representation. Combine its installation callback with
  `Numeric.Source.Whole.Clients.reader` to recover family calls as well.
  The [regressions](../../../Silmaril/Logic/Lem/Directives/Linker/Sized/Tests.lean)
  check the complete example and compare both selections, excluded
  bodies, constraints, aliases and argument order with the pin.

Standard and the mixed expression reader share the vector symbol
map used by [numeric replay](../../../Silmaril/Logic/Lem/Numeric/Source/Meaning/Replay.lean).
`Numeric.Adapter.operationsAt_eq` and `adapterUsing_eq` identify it
and the hooks with their transports along the carrier equality.
The kernel can thus compare vector literals at the actual call.

### Indexed replacement certificates

The structural [`Settings.Rule.indexed`](../../../Silmaril/Logic/Lem/Reconstruction/Language/Settings/Defs.lean)
covers selected function and field replacements beyond Standard's
automatic checker. Resolve the [subject](../../../Silmaril/Logic/Lem/Reconstruction/Language/Settings/Indexed/Defs.lean)
in the preceding scope. A local pending family must match both the
lowered promise and the frozen qualified signature. An override keeps
the live signature. A field uses the original record parameters, label
and slot from the indexed selector table. An ordinary field takes
precedence. The width domain must be inhabited. For every admitted
assignment, open the written names in order and type the original RHS
at the residual type. Hidden dictionaries are outside the RHS scope.

`Store.tokenFamilies` declares indexed quotations. Each reference needs
an admitted specialization. [`quotation_denote`](../../../Silmaril/Logic/Lem/Reconstruction/Language/Settings/Indexed/Quotation.lean)
uses the same token meaning at the same spelling and specialized scheme,
even when widths erase identically. [`Indexed.sound`](../../../Silmaril/Logic/Lem/Reconstruction/Language/Settings/Indexed/Thms.lean)
transfers the closed Core equation to the original operand when all
emitted steps realize the source operations in one model. For functions
the equation holds for every hidden dictionary and type assignment.
For fields, one allocated record head and slot must have the right
type and projection at every width. `Projection.on_build` computes
that component on a constructed record. These certificates leave
Standard's search unchanged and provide no interpretation of arbitrary
backend text or guarantee about generated files.

The [source tests](../../../Silmaril/Logic/Lem/Reconstruction/Language/Settings/Indexed/Tests.lean)
use a class-qualified quoted application and a quoted selector.
Run `lake build --wfail +Silmaril.Logic.Lem.Reconstruction.Language.Settings.Indexed.Tests`.
For both HOL4 and Isabelle declarations, the
[pinned input checker][term-source] accepts these forms, including a
function-valued indexed field. It rejects duplicate names, wrong
components and unresolved class calls in replacements. It also accepts
`field first r = (r.other : vector bool 2)` when both fields have type
`vector bool ''n`. The [RHS checker](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2698-L2714)
does not enforce the returned length constraints there. At width zero
the declared projection and this annotation already have different types.

### Constrained signatures and implementations in another block

Stock Lem accepts the following two files. The [checker][term-source]
resolves the subject, takes the written formals from its **plain** type
and rejects unsatisfied class constraints in the RHS.

```lem
(* base.lem *)
class (Tag 'a) val tag : 'a -> bool end
instance (Tag bool) let tag x = x end
val f [`alt`] : forall 'a. Tag 'a => 'a -> bool
```

```lem
(* client.lem *)
import Base
declare hol target_rep function Base.alt x = true
declare isabelle target_rep function Base.f x = false
assert p : Base.alt true
```

The call requires a `Tag bool` instance even though neither body uses
it. A body can call `Base.tag true` with the preceding instance.
`Base.tag x` fails at the rigid type variable. Adding a formal for the
dictionary also fails. In the example stock prints `T` and `False`.
The Lean regression proves the two observations and the equation for
arbitrary carriers, dictionary fields and arguments.

Import [`Directives.Linker.Forward.Thms`](../../../Silmaril/Logic/Lem/Directives/Linker/Forward/Thms.lean).
Use `Forward.linkSources t ss [["Base","f"]]` or `Forward.linkParsed`
with the original batch. Supply canonical keys, even when a directive
uses an ASCII alias. The [supplement](../../../Silmaril/Logic/Lem/Directives/Linker/Forward/Adapter.lean)
reserves spellings at the original `val`, retaining its tuple shape,
rigid type parameters and ordered class constraints. No symbol exists
until the selected definition. The later directive can be in the same,
parent, child or sibling module or an importing file. It checks the
curried RHS in that scope with **no** dictionary locals. It then
abstracts over the required dictionaries and records the qualification
for ordinary class application. Other keys use the existing policies.

The [batch check](../../../Silmaril/Logic/Lem/Directives/Linker/Forward/Check.lean)
requires a duplicate-free list matching all reservations. For each key
`Linked.equation` recovers the two ordered installations, the frozen
scheme, the checked RHS and the matching definition in the linked
code. The low-level hooks alone do not guarantee discharge.

* `Equation.sources`, `.lowers` and `.runtime` tie the original
  declarations to the final term and runtime symbol.
* `Added.bijective` gives unique expansion for this definition and its
  note. `Equation.models` gives the equation for every type assignment
  and dictionary tuple in every final model of the contract obtained by
  following the actual definition and suffix. The body is evaluated in
  the reduct at the directive. The prefix contract and installation
  policy are parameters.
* `Equation.eval` additionally takes a matching intrinsic reader tree
  and the data, list and expression laws in that reduct. It gives the
  same equation for the tree's independent denotation.

The [examples](../../../Silmaril/Logic/Lem/Directives/Linker/Forward/Tests.lean)
use `CrossTarget.Spine.checkStrict` on both links and the same
`paired_source.py` runner. An unused bare `val` may pass stock but
cannot discharge a requested key. An invalid Coq-only body may pass
both selected links and fail strict checking. The supplement excludes
foreign quotations, length families, existing definitions and dedicated
primitive installations. It does not register an inline expansion,
validate emitted target terms or assert agreement of distinct targets.

An ordinary `let {isabelle} f x = tag x` **can** use the declared
dictionary. Link that selection with Standard and use the supplement
only on the side with the pure representation. The mixed regression
passes `Spine.checkStrict`.

For an ordinary `let {ocaml} f x = tag x` between the constrained
`val` and both representations, neither prover installs the binding.
The existing strict check for a private alternative requires a live
symbol at that point. [`Forward.checkJoint`](../../../Silmaril/Logic/Lem/Directives/Linker/Forward/Joint.lean)
reuses the manual selection checks and `Spine.checkAccounted`. Only
an OCaml-only ordinary binding can use the additional rule. Both
sites must have the **vacant** primary, the original preceding local
signature, the frozen qualification and an unambiguous plain type.
The rule checks the original binding with the ordered dictionary
locals in each actual world, comparing the scopes and loading matching
instance tables there and at the end. An instance registered later
cannot discharge a ground call here.

`Alternative.Pair.atSource` identifies the original binding on both
sides. `Alternative.Body.stable` transports its checked term's value
without installing it or equating it to either representation.
`joint_iff_strict` recovers the strict manual policy when there are
no such additional witnesses. The inactive rule gives no OCaml
execution semantics.

### Representing an existing value

The default `verifyStored` uses the original definition at the canonical
key and the [symbol comparator](../../../Silmaril/Logic/Lem/Elaboration/World/Thms.lean)
of the current world. For example, all three of these alternative
representations check if `f x y = Base.g x y` and `keep` is an ASCII
alias of `g` in `Base`.

```lem
declare hol target_rep function f x y = Base.keep x y
declare hol target_rep function f x = Base.keep x
declare hol target_rep function f = Base.keep
```

Use only one at a time. The first selected explicit representation
locks the key. [Kernel replay](../../../Silmaril/Logic/Lem/Directives/Linker/Examples.lean)
proves link success, the exact replacement key and a client assertion
with a forward alias and both arguments omitted.

[`compareFunctionsWith cmp t u`](../../../Silmaril/Logic/Lem/Directives/Linker/Agreement.lean)
introduces missing trailing binders, then calls `compareBodiesWith`,
which contracts beta redexes in one pass. [`Inline.eval_eta`](../../../Silmaril/Logic/Lem/Directives/Inline/Thms.lean)
proves that introducing the formals preserves meaning under arbitrary
binders. The comparison leaves the installed term unchanged.

[`compareFunctionsWith_iff`](../../../Silmaril/Logic/Lem/Directives/Linker/Thms.lean)
characterizes acceptance by equality of the resulting Core terms and
successful self-comparison for every symbol still present.
`compareBodiesWith_iff` gives the corresponding result without adding
binders. `cmp : F.SymbolEq` either proves equality at a common scheme or
declines. `sameRef` compares schemes and every type argument, including
unused parameters. `sameSyntaxWith` checks lambda domains, variable
indices, literals and applications. Erasure injectivity and the beta
and eta laws yield equality of the original bodies in **all** type
models and interpretations.
The [counterexample](../../../Silmaril/Logic/Lem/Directives/Linker/Tests.lean)
uses one symbol of scheme `forall 'a. bool` whose value distinguishes
singleton carriers. Comparing just the instantiated result types would
accept an unsound equation.

This procedure can decline opaque symbols and does not decide general
equivalence. It expands only the result arrows of the scheme.
If the structural check fails, `verify` tries every input of a
monomorphic Boolean function of at most eight Boolean arguments in
the designated runtime. A custom `Verifier` must prove agreement
between the actual candidate and resolved symbol at **every** type
assignment. Failure to prove the equation is a diagnostic. The default
adapter supplies no interpretations for foreign tokens.

The [optional example policy](../../../Silmaril/Logic/Lem/Directives/Linker/Combinators.lean)
interprets four HOL spellings and two Isabelle spellings in Function.lem as typed identity,
constant, composition and argument exchange. Their lambda terms satisfy the
stated equations on all carriers. This policy is separate from the
[HOL4 kernel name checks](logic-hol4.md). It proves nothing about an
external string parser or an unknown theory.

The optional
[Boolean token adapter](../../../Silmaril/Logic/Lem/Directives/Linker/BooleanTokens.lean)
assigns logical meanings to the five HOL and five Isabelle spellings
from Bool.lem. `BooleanTokens.adapter t D` emits the existing
[negation and binary combinators](../../../Silmaril/Logic/Lem/Sugar/Operators/Thms.lean).
Each interpretation is independent of the name being replaced.
The verifier must still establish the equation on all inputs.

With the directive adapter first and
[pattern rules](lem-patterns.md) for the original definitions, the
[composed policy](../../../Silmaril/Logic/Lem/Directives/Linker/BooleanTokens/Defs.lean)
is `BooleanTokens.withPatterns t D`.
[`BooleanTokens.lowered`](../../../Silmaril/Logic/Lem/Directives/Linker/BooleanTokens/Thms.lean)
proves the indicated propositional law for every lowered token under
arbitrary binders, even after further files extend the runtime.
`BooleanTokens.linked_infix` needs only a development, an input
occurrence and selection at that target. It resolves the original name
to a canonical key whose symbol agrees with a term satisfying the
logical law. The scalar library can also retain representation sites as
obligations. When it takes priority, recording a site supplies no
such equation.

Compose the optional
[ordering policy](../../../Silmaril/Logic/Lem/Directives/Linker/OrderingTokens/Defs.lean)
`OrderingTokens.adapter t D` **before** the generic directive adapter.
For [Basic_classes.lem lines 86–101](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L86-L101)
it checks the ordered nullary variant and the nominal type, then maps
the HOL tokens `LESS`, `EQUAL` and `GREATER` to the actual `LT`, `EQ`
and `GT` constructor symbols. No fresh type or value is allocated.
The subject must resolve to the matching constructor. A same-typed
variable, shadowed constructor or swapped token fails.
[`OrderingTokens.linked`](../../../Silmaril/Logic/Lem/Directives/Linker/OrderingTokens/Thms.lean)
recovers the site, full scheme and source equation for each active term
directive in the datatype and ordering policy. `OrderingTokens.tagged`
uses the datatype's `Exposes` law at that key to identify the term's
value with the tagged injection. `OrderingTokens.accounts` supports
template inversion in larger policies. The corpus test replays the
original block, including inactive OCaml and Coq mappings. Importing
or independently verifying HOL's `ternaryComparisonsTheory` is separate.

For the standalone policy, `linked_directive` accounts for every active
directive in the original inputs. `linked_template` gives the checked
source equation for every selected term template, inline and
transformation. For a composed policy, `linked_template_of` needs
`Accounts` for that source node. Each component must justify the
directive rules for this node or exclude it. `Accounts.union` combines
that evidence, including for the example token policy.
`Preserves.frame_eq` states exact preservation of the
frame for administrative jobs and source type identities.
`Metadata.published` proves that readback prepends the installed setting.
`published_alias` proves its spelling points to the same key in both
the visible and exported namespace. `linked_ascii` starts from the
original unrestricted source occurrence. With `Accounts` for that node
(`Accounts.self` for the standalone policy), it recovers the resolved
subject, valid publication and final typed lookup. A local pending
signature is discharged at the promised scheme or numeric profile.
For example, the following checks at one polymorphic key.

```lem
val (++) : forall 'a. 'a -> 'a -> 'a
declare ascii_rep function (++) = `first`
declare ascii_rep function first = `keep`
let inline keep x y = x
```

`Preserves.promised_shape` traces the optional grouping of a signature such
as ``val f [`foo`] : bool * bool * bool`` to its original type in the declaring
scope. The primary and its aliases share that grouping. Signed templates
and overrides check their body at the canonical scheme key. Applications
pass the known operand grouping to the common checker before contraction,
including when joint inference supplied the arrow. A nested pair and a
triple can have the same Core carrier. They cannot be interchanged at
these sites. Legacy callbacks decline when a grouping check is required.

The source alias is visible immediately, but using its value before
the definition fails. Put numeric family definitions under the primary
spelling. Their aliases can be used after discharge. A nested block
cannot forward an unresolved promise from its parent.

Compose [`Elaboration.Unavailable.adapter t D`](../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Defs.lean)
before the directive adapter to process a selected empty function
representation. The common linker checks the preceding local signature
and its spellings. `undefined_not_template` and `representation_locked`
separate expansion from Lem's [override check](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck_ctxt.ml#L164-L182).
An unavailable key can still have a rename, ASCII spelling, compile
message and termination setting.

`linked_ascii_or_unavailable` gives the ordinary `LinkedAlias` result
or an `UnavailableAlias` with a checked signature, both lexical lookups
and neither runtime lookup. It needs `Accounts` for the spelling in the
remaining policy and registry separation, which the
[source and continuation checks](../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Thms.lean)
establish. `no_inline_of_no_symbol` rules out cached expansions without
a symbol. `Accounts.unavailable` composes with the template inversion
proof for nonempty sites. The corpus replay combines the ordering
declaration with [all five defaults](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L166-L196)
on HOL and Isabelle. The [import tests](../../../Silmaril/Logic/Lem/Directives/Linker/Output/Tests.lean)
use a second spelling before confirmation and a third in another file.
Calling the latter fails on HOL and uses the selected body on Isabelle.

The [use-site checker](../../../Silmaril/Logic/Lem/Directives/Linker/Use.lean)
specializes the stored term without resolving its free globals again.
The original definition remains in `Frame.bodyAt`. A checked override
updates `World.inlineAt` using `Extension.replace`. Joint inference
supplies type hints only, including for ordinary applications with
inline arguments such as `uncurry const`. Local binders shadow globals.
`arrowHint_sound` recovers the two resolved expressions from a proposed
arrow. `applicationTypes_iff` characterizes the proposals for a resolved
expression by declarative Core typing. The entire application must have a
unique elaboration consistent with the optional result type. An unused
type parameter can violate uniqueness even when both domain and codomain
are fixed. The checker reads the arrow from the function before casting
the application to the requested type. This lets the kernel reduce the
proposal when a nominal type's parameter vectors are equal only by
function extensionality. The enclosing policy checks both children again.

`Unfold.ordinary` and `Apply.ordinary` recover the corresponding global
and application judgments with equal values on all environments.
For the standalone policy, `ordinary` removes **all** adapter steps
from an entire expression derivation. In the same signature and lexical
scope the very same source and type have an ordinary derivation with
equal values for all type assignments and environments of the designated
runtime. The [kernel example](../../../Silmaril/Logic/Lem/Directives/Linker/Examples.lean)
uses [literal replay](lem-shallow.md) to prove link success, the exact
expanded term and the truth of the client assertion.
`Same.map` preserves equality through later file extensions.
`Installs.realized` gives the lowered source body and its symbol equation
in the final world. `Denotes.instances` specializes that equation under
arbitrary binders. The [target results](../../../Silmaril/Logic/Lem/Directives/Linker/Targets.lean)
transfer open equations to independent HOL and Isabelle/HOL models with
`ToHOL.Representation`, and Boolean validity to the induced HOL4 family.

The file checker is target-specific. Inactive declarations follow the
common layout rules. It does not check excluded bodies at other backends.
Fields, numeric type parameters, distinct carriers, target sorts, pattern
families, special formats, undefined representations and active backend
imports have no default interpretation. Unclaimed active extensions are
errors. Put specialized adapters before the generic one for overlapping
forms. Explicit signatures can be needed for mixed syntax. Synthetic
parameter names for existing schemes cannot resolve written type variables.

### An unavailable inline default

In [Num.lem](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L276-L278)
the selected prover implementation immediately follows an unrestricted
inline whose right-hand side is unavailable.

```lem
val natCompare : nat -> nat -> ordering
let inline natCompare = defaultCompare
let inline {coq; hol; isabelle} natCompare = genericCompare natLess natEq
```

[Standard](lem-standard.md) includes this policy in `Prepared.hooks`.
In custom policies put
[`Fallback.adapter t D`](../../../Silmaril/Logic/Lem/Directives/Linker/Fallback/Defs.lean)
before the unavailable and directive adapters.
The policy reads the current block from the linker. It recognizes
consecutive inlines with the same primary name. The first
has no formals or annotation and refers directly to a visible unavailable
signature. Its type must instantiate to the exact local pending type.
The second has an explicit positive target list including the chosen
backend. The first installation records the original declaration under
the pending key and preserves the frame. Only the second supplies a
body. No fresh implementation is assigned to the unavailable key.
Implemented defaults still require the ordinary agreement check.

[`Fallback.linked`](../../../Silmaril/Logic/Lem/Directives/Linker/Fallback/Thms.lean)
starts from an active bare inline in any source module. Either it has
the ordinary equation, or the next declaration implements the promised
signature. The latter result includes lexical resolution of the default,
the type substitution and a derivation for the overriding RHS in the
immediately following scope. Its equation holds at every assignment in
the final model.

- `following_iff` characterizes selection by the second declaration in
  `Scope.remaining`, its positive target list and its binding name.
- `next_job` recovers both spans, the file, the lexical block, the
  prefix and tail, and the override job from the same build.
- `linked_site` starts from one installation job. `linked_bare`
  starts from an input occurrence and `linked_pair` from a top-level
  pair. Each requires `Accounts` for the two nodes in the other
  policies. `linked` discharges this requirement for the unavailable
  and directive policies. `accounts_other` excludes fallback rules
  from judgments about any node other than a bare default.

For a Standard link `b`, use
[`Fallback.certificate? b ["Num", "natCompare"]`](../../../Silmaril/Logic/Lem/Directives/Linker/Fallback/Standard.lean).
The result identifies the original scope, span and job at that key.
Its `discharged` field contains the provenance of the selected sibling
and `Implements`, including the typed RHS and final runtime equation.
The lookup checks the premises of `Standard.Linked.inlineDefault`.
By `fresh_values`, an implemented fresh primary must publish a value.
An empty value list therefore selects the discharge alternative.
The lookup can decline if a class or Bool rule competes at the first
job or at any explicitly targeted inline for this primary.

The [kernel example](../../../Silmaril/Logic/Lem/Directives/Linker/Fallback/Tests.lean)
introduces a nested pair via `linkAfter`. It checks that the imported
default stays vacant and two client calls use the new implementation.
A regression duplicates a default **including its spans**. A later
pair in the same file cannot authorize the first occurrence.

The executable replay checks the selection of all eight comparison pairs
in Num.lem on HOL and Isabelle. It links the three unchanged `natCompare`
declarations with the original `natLess` specification and
[ordering, defaults and generic comparison](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L86-L204)
from Basic_classes. It adds Num and the client via `linkAfter` without
changing the policy. The test supplies `natEq` as the absence of strict
order in both directions. An importing client checks all three outcomes.

A separate kernel replay uses the actual
[`natEq` definition](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L243-L244)
and the [structural equality specification](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L55).
Pass `--all-comparisons` to extend this replay to `natural`, `int`,
`int32`, `int64`, `integer`, `rational` and `real`. Each test assembles
the original declaration groups and checks their parses. It prepares
carriers for opaque numeric types before linking the dependency. The
real case uses `Standard.fullReals`.

For any certified Standard predicate interpretation, the kernel checks
the following on both targets.

- In the [ordering block](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L86-L105),
  HOL replaces `LT`, `EQ` and `GT` in that order. Isabelle replaces none.
- Continuing the Standard link installs saved expansions for equality
  and comparison. The certificate for the comparison identifies the
  byte span of the original bare reference. `defaultCompare` remains
  visible as an unavailable signature and absent from both runtime tables.
- Removing just the selected override from the Num text makes the same
  continuation fail at the byte span of the `defaultCompare` reference.

These proofs check linking without evaluating logical equality or real
arithmetic. Agreement with OCaml's polymorphic comparison is outside
the result.

## Inlines excluded from a link

Lem [restricts inline formals][inline-manual] and [checks the body][inline-source]
even if the requested backend will never expand it. For example, a HOL
link can retain an ordinary `f` and skip `let inline {ocaml} f x = missing`.
Selection and checking the name's profile alone miss the unbound variable.

- [`Directives.Inactive.checkInlines`][inline-check] checks every excluded
  inline of one `CrossTarget.Spine` using ordinary schemes.
  For numeric schemes use `checkTemplates` below. Pass `.standard linked` for a
  Standard development. This check leaves all publications and jobs
  unchanged. It does not perform the joint selection or instance checks.
- [`CrossTarget.Spine.checkStrict`][strict-inline] requires private checks
  on both spines when **neither** selected an inline. `Strict.excludedInline`
  gives an ordinary or numeric pair for the original occurrence. Both
  sides have the same primary, scheme, lexical resolution and preceding
  factories. If one backend selects the binding, it already has a job.
- Use `checkInline d path span targets binding` for a particular original
  occurrence. [`Site.atSource`][inline-site] uses its membership in
  `CrossTarget.declarations d.source.inputs` and unique location to identify
  the entire node. Use the batch API to obtain this connection automatically.

The cursor starts at file entry or after the preceding installation.
It replays common lexical actions while consuming the original ordinary
jobs in order, checking their kind, key, signature, RHS location and
resolution data. It never recompiles a definition. `Site.extensions`
places the recovered world inside the actual development. `Site.notes`
proves these ordinary steps leave the earlier component histories unchanged.
The next installation bounds the walk.

The checker resolves local ASCII aliases, rejects duplicate formals and
constructor patterns, and checks arity **before** dictionary arguments.
The earlier scheme must also agree with the final declared scheme.
The subject is hidden from ordinary runtime lookup. Previously expandable
ordinary references can use their canonical symbols in the cache-free
private view. `Candidate.typed` gives a mixed child lowering or a class
translation with the preceding factories and the declared prerequisites.
Hidden methods and type-only imports use the class adapter's private
signature rules. These checks confer no runtime availability.

[`Candidate.closed`][inline-laws] abstracts the ordered dictionaries.
`Candidate.eval_closed` recovers the value of the checked child on
those dictionaries. Supply an interpretation of **all** referenced
symbols, including private imports. `Linker.insertBody_apps_iff`
characterizes when replacing a reference and beta-contracting its
application under arbitrary binders preserves the result. The original
closed candidate and symbol must agree at the actual type substitution
and values of the supplied arguments. The result can itself be a
function. There is no assumption that two selections have the same
implementation.

The ordinary check can decline a valid inline without a preceding local scheme,
with length parameters or ambiguous tuple grouping, with a reference to
its own earlier implementation, or requiring a return from another
module inside the lexical walk. It does not reinterpret foreign strings.

```sh
lake build --wfail +Silmaril.Logic.Lem.Directives.Inactive.Tests
python3 -B tests/lem/inactive_inlines.py --compiled
```

The [regression][inline-tests] includes a kernel check where a caller
variable becomes index one under the remaining binder. Changing which
argument the alternative returns leaves the selected assertion unchanged.
The [finite differential test][inline-replay] covers late instances,
missing variables, mistyped bodies, quotation rejection and aliases.
It also compares the original excluded sites in five unchanged library
files. The HOL selection has seven and Isabelle has three, including
`Bool.imp`, `Basic_classes.pairEqual` and `Function.id` on both.

[inline-manual]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/own_lem_files.md#inlining
[inline-source]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2450-L2507
[inline-check]: ../../../Silmaril/Logic/Lem/Directives/Inactive/Check.lean
[inline-site]: ../../../Silmaril/Logic/Lem/Directives/Inactive/Site.lean
[inline-laws]: ../../../Silmaril/Logic/Lem/Directives/Inactive/Thms.lean
[inline-tests]: ../../../Silmaril/Logic/Lem/Directives/Inactive/Tests.lean
[inline-replay]: ../../../tests/lem/inactive_inlines.py
[strict-inline]: ../../../Silmaril/Logic/Lem/CrossTarget/Private/Thms.lean

## Function representations excluded from a link

The [manual][term-manual] allows a replacement to supply fewer
arguments than the function takes. The [pinned checker][term-source]
peels off their types in order and checks the RHS at the residual type.
It rejects unsatisfied class constraints even if the subject declares
those constraints. For example, given a method `tag : 'a -> bool` of
`Tag 'a` and a function `f : forall 'a. Tag 'a => 'a -> bool`,
`declare coq target_rep function f x = tag x` needs an instance.
`f x = true` needs none. Both declarations would otherwise disappear
from a comparison of the two prover job lists.

In [`Directives.Inactive.Replacement`][rep-check], use
`checkReplacements (.standard linked)` for a single selection or
`checkWitness` for the original path, span and replacement operands.
The ordinary function case remains available as `check`.
`Spine.checkStrict` requires a pair when both selections skip a
quotation-free term replacement. `Strict.excludedReplacement` recovers
either the pair or the exact outstanding foreign occurrence. The pair
agrees on canonical key, qualified scheme, lexical resolution and earlier
ordered factories. `Pair.factories` recovers a common `Factories.Table`
for both replacements and inlines. It makes no claim of equal meanings.

- `Body.template` witnesses the existing `Linker.TemplateAt` rule on
  the requested target. The subject must resolve at the declaration,
  including qualified imports and ASCII aliases. Formal variables are
  distinct, the slot must be unlocked and the arity bound counts only
  ordinary arguments.
- Use `site.atSource` with occurrence membership as for inlines.
  `Body.prior` and `finalType` check the earlier and final profiles.
  A type-only subject uses the original class information and remains
  unavailable. `body.typed` witnesses lowering in the private view with
  **no** dictionary slots. The curry operation preserves formal order
  and any remaining function type.
- [`outstanding inputs selections`][rep-foreign] lists excluded term
  representations needing backend interpretation. These include infix
  tokens, special formats and quotations anywhere in a replacement or
  its annotations, even empty tokens. The list retains the original
  declarations. Neither their typing nor their meaning follows from
  strict coverage. Inspect each selected link's `foreignSites` separately.
  An empty RHS is an availability directive.

### Meaning at a use

[`Body.eval_dictionaries`][rep-laws] proves that applying the lowered
candidate to arbitrary typed dictionaries under open caller binders
returns the value of its checked plain body. For a partial or full
application, use `Linker.insertBody_apps_iff` with `Body.closed`.
The necessary and sufficient condition is agreement on the particular
type instance and supplied arguments. The checked body alone does not
establish this condition.

For a stronger sufficient condition, `Body.agreement?` compares the
beta- and eta-expanded candidate with the earlier saved definition.
On success, `Agrees.substitute` proves substitution preserves the
canonical symbol in the preceding runtime extended by **any** model
of the private imports. Failed comparison is inconclusive.

### Replays and limits

```sh
lake build --wfail +Silmaril.Logic.Lem.Directives.Inactive.Replacement.Tests
python3 -B tests/lem/inactive_inlines.py --extended
```

The [small tests][rep-tests] check a parsed partial application in
the kernel. On different Boolean operands the candidate and symbol
return different results. On equal operands they agree. The extended
[replay][inline-replay] compares 22 probes with the pinned compiler
and runs the strict check on 11 unchanged files. HOL checks 18
excluded quotation-free replacements and Isabelle checks 16.

| Pinned source | Additional check |
| --- | --- |
| [Basic_classes.defaultCompare][rep-basic] | The Coq body returns `EQ`. Neither prover link acquires a callable symbol. |
| [Maybe.isJust and isNothing][rep-maybe] | HOL privately checks the two Isabelle bodies. |
| [Relation.relFromSet][rep-relation] | The TeX identity agrees with the saved definition including its two dictionary arguments. |
| [Word][rep-word] | All 14 Coq projections differ from the corresponding prover operations. |

[`Word.refute?`][rep-refute] matches the canonical key, complete
scheme and checked plain body against a global-free projection.
`differs32` and `differs64` give counterexamples for every bit operation
in the existing word model. For example, complement at zero gives
all ones, while the projection returns zero. These are theorems
about the Core interpretations. The full-file replay executes
proof-producing checks at the individual occurrences. It does not
execute or certify generated Coq code.

The ordinary function check shares the inline cursor's lexical,
self-reference and tuple limits.
It does not collect previously skipped writes in the namespace. The
[separate overlap audit](lem-cross-target.md#limits-and-checks) covers
local spellings and known aliases. The [format and sort audit](#special-function-formats-and-backend-sorts)
checks the arguments of special function formats separately.

[term-manual]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/backend_linking.md#simple-target-representations
[term-source]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2698-L2814
[rep-check]: ../../../Silmaril/Logic/Lem/Directives/Inactive/Replacement/Check.lean
[rep-foreign]: ../../../Silmaril/Logic/Lem/Directives/Inactive/Replacement/Source.lean
[rep-laws]: ../../../Silmaril/Logic/Lem/Directives/Inactive/Replacement/Thms.lean
[rep-tests]: ../../../Silmaril/Logic/Lem/Directives/Inactive/Replacement/Tests.lean
[rep-refute]: ../../../Silmaril/Logic/Lem/Directives/Inactive/Replacement/Word.lean
[rep-basic]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L166-L175
[rep-maybe]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L103-L123
[rep-relation]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/relation.lem#L32-L38
[rep-word]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/word.lem#L520-L688

## Excluded types, families and fields

Use `Directives.Inactive.checkTemplates (.standard linked)` on a single
selection. For declarations skipped by both selections, use
`Spine.checkStrict`. Each candidate comes from `Inactive.locate` at the
original scope and world. These checks allocate no symbols or carriers.
In particular they cannot make a type-only signature callable.

- [`Strict.excludedType`][type-alt] gives a pair for a plain RHS or
  membership in [`Directives.Readback.sites`][native-sites]. Check
  both saturated operands under the same distinct type and length
  parameters in their declared order. The private pair compares the
  two symbolic operands separately. `TypeRep.Body.identity?` proves
  carrier equality at all sizes for identical types. `agreement?`
  also tries the supplied carrier bindings at one size.
  `TypeRep.Agrees.subst` and `trans` transport and compose equations
  valid at every type and size assignment.
- [`Family.Body`][family-alt] retains the installed or pending family
  profile, original specification or frozen constraints, a witness
  that the ranges are inhabited, and symbolic lowering before erasure.
  The paired check compares the full profiles, numeric constraint
  tables and ordered preceding class instances. An inline may consume
  its subject's dictionaries. A replacement must resolve any class
  operation without them. `eval_inline`, `eval_rep` and
  `eval_specialize` relate the candidate to the lowered term for
  **any admitted size**, given the data and vector interpretations.
  Use `Linker.insertBody_apps_iff` on the resulting Core instance.
  `InlinePair.ordinary` and `Replacement.Paired.ordinary` recover
  the old pair for a value scheme.
- [`Field.Body`][field-alt] requires the field binding, including
  the grouping and selector scheme. The first argument is the record.
  A same-named value remains available independently. Given the
  allocated field signature, matching scheme and included datatype
  operations, `project_iff` compares substitution on that receiver
  to projection through the tree isomorphism. A replacement selecting
  another field of the same type can type-check.

The [pinned type checker][type-source] treats a bare quoted type name
without formals as a rename, even at positive arity. A substitution
has to supply the full arity. A quoted name anywhere in a type, including
inside a function argument, remains in the list of native sites. That
branch alone establishes neither formation nor agreement.
Types and fields check earlier writes in the same block. Collisions
across scopes and aliases are outside that check. The family checker
requires a signature and support in the symbolic expression checker.
Fields require a non-indexed selector scheme with unambiguous grouping.

```sh
I=Silmaril.Logic.Lem.Directives.Inactive
lake build --wfail "+$I.TypeRep.Tests" "+$I.Family.Tests"
python3 -B tests/lem/inactive_inlines.py --extended --templates
```

The [template replay][inline-replay] adds eleven probes and the exact
[Cmm carrier declarations][cmm-types] at their original line numbers.
It checks source acceptance, HOL4 and Isabelle emission, each private
link and the strict pair separately. The pin accepts a reversed type
and length parameter for `vector`. The strict check rejects it.
The pin type-checks four numeric probes but fails during HOL4 emission.
The two models both have carrier evidence for all three HOL
substitutions in Cmm, even though Isabelle selects none. Neither
model's binding table proves the three OCaml equations. The actual
replacement for `cvalue` names `location_hol` or
`location_ocaml string`. The replay uses lines 174–197 only.

[type-alt]: ../../../Silmaril/Logic/Lem/Directives/Inactive/TypeRep/Thms.lean
[family-alt]: ../../../Silmaril/Logic/Lem/Directives/Inactive/Family/Thms.lean
[field-alt]: ../../../Silmaril/Logic/Lem/Directives/Inactive/Replacement/FieldUse.lean
[native-sites]: ../../../Silmaril/Logic/Lem/Directives/Readback/Sites.lean
[type-source]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2816-L2867
[cmm-types]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L174-L197

## Competing pattern families

For an ordinary `pattern_match`, [check the individual declaration](lem-pattern-families.md)
with `Family.checkSite`. Use [`Directives.Family.Priority.Thms`][priority]
when several declarations might implement the same match. These are
opt-in judgments. Registering a family alone leaves the ordinary
expression checker unchanged. In particular, it can still interpret
an unrecognized bare name as a **binder**.

The [manual grammar][priority-manual] permits several declarations.
At the pin, the [pattern checker][priority-lex] classifies a name at
its use. [Family registration][priority-reg] prepends the new family
and removes its targets from the datatype default. The backend
[matrix compiler][priority-split] takes the first applicable family
containing **all** constant heads in the column. A later registration
can change the split of an earlier match. It cannot turn a variable
pattern into a constructor.

1. Call `column ns names ty (rows.map Prod.fst)` with the **use's**
   namespace, local names and type head. This fragment accepts
   constructor applications and wildcards with at least one head.
   `Column.request_origin` recovers the located occurrence, canonical
   key, absence of local shadowing and written arity.
2. At the end of a linked prefix use `linked col t build`. For a
   match inside a longer history, split the ordered sites at its use
   and use `chooseAt col t prior later`. By `chooseAt_iff`, each key
   must already have a constructor tag or a matching typed signature
   in a preceding selected family. Different keys may have different
   witnesses. The caller supplies the source cut. The pin's initial
   name check can also consult registrations for other targets.
   This checker conservatively declines those without a witness here.
3. `latest_iff`, `latest_append` and `winner_iff` characterize
   selection in the given order. An unresolved header or an ill-typed
   winner fails closed. A family covering only part of the column
   can be skipped in favor of an older explicit family. Even that
   partial declaration disables the datatype default. By `default_iff`,
   `choose` returns `ok none` only when no relevant registration
   intervenes. The datatype case still needs its own evidence.
   `considered` and `Winner.origin` connect a linked search to its
   original selected declarations.

With a case function, `Winner.lookup_member` preserves the checked
symbol through the suffix. `Winner.resolver` uses
[`Checked.constructor`](lem-pattern-families.md#using-a-member-in-a-pattern)
only on the **located** paths of the column. Supply its Boolean and
field-payload equations and a typed payload for misses. All other
paths retain the base resolver. `Winner.step` constructs the existing
`Pattern.Linker.ResultStep` in the world following the supplied
history. It requires exact resolution of the rows, tuple consistency,
and the original scrutinee and **every** RHS checked in its own scope.
For a later backend choice, keep the original row interpretations and
bindings fixed.

`Winner.Branches` relates each callback on its constructor's inputs,
and the default outside all constructor images, to the first source
row. It never evaluates the proposed case call. Separately prove
`Checked.Realizes` at the result type in the winning site's reduct.
Then `first_iff` identifies the call's result, `compile_eq` equates
it with the ordinary pattern compiler, and `target_iff` characterizes
the emitted equation against any candidate in the target model.
`agree_after` transports the comparison through any signature map
when the larger model restricts to the original table. These laws
supply neither arbitrary case equations nor a proof of printer output.

The [kernel example][priority-tests] links two files, then reads the
definition jobs of an importing client. On the same occurrence of
bare `yes`, `binderWithoutView` proves the base resolver binds a
variable and `readFirst` proves the family resolver matches the
imported value. A variable would make the wildcard unreachable.
HOL4 selects the singleton for this match and the older pair for
the qualified two-head match. Isabelle selects the pair twice.
The HOL4 example derives the singleton law,
row order, scoped step and agreement with the ordinary decision tree.
A changed default violates the row obligation. The Isabelle example
proves that the first wide call returns its input. Both model
witnesses solve the linked definitions. The [printer comparison][priority-run]
also moves registrations after the use and tests a masked datatype
default. With no covering family Lem warns and prints a raw match.
Here the explicit split is rejected.

```sh
lake build --wfail +Silmaril.Logic.Lem.Directives.Family.Priority.Tests
python3 -B tests/lem/family_priority.py
```

### Indexed and class-qualified pattern families

For a selected header **with or without a named case function**, use
[`Family.Indexed.extend`][indexed-check] with the prepared policy's
`p.adapter`, `p.classes` and `p.qualifiedPart`. Registration leaves
the frame unchanged. It neither installs new names nor licenses
exhaustiveness. The [pinned checker][indexed-pin] matches the original
constructor result and then specializes the fields.

```lem
type box ''n = | Box of vector bool ''n
declare {hol; isabelle} pattern_match exhaustive box ''n = [Box]
```

* [`Registration`][indexed-defs] applies the written formals in order
  before partitioning types and lengths. Each distinct canonical member
  resolves in the namespace preceding the directive. Its implementation
  comes from ordinary lookup or the complete numeric family. Any type-class
  prefix comes from the same policy's declaration notes. The numeric
  matcher proves that the visible result determines both substitutions
  and all member ranges hold for **every** header length. Headers cannot
  introduce extra range assumptions. The field count excludes dictionary
  arguments and is fixed before substitution.
* At the match, supply `Priority.column`, the linked prefix's ordered
  sites and the same class and numeric note projections to `Indexed.choose`.
  It uses `Priority.latest`, including ordinary competitors.
  `Winner.exactCheck` records the result of rechecking the winner
  at its original cut. Failure never reveals an older
  registration. [`Winner.use?`][indexed-use] takes one length assignment
  and type substitution. It transports each original symbol and selects
  evidence from the ordered factories and typed dictionary locals at the
  use. `sized_after` preserves the whole shallow family.
* [`Use.eval_ctor`][indexed-thms] relates the lowered member to the
  independent dictionary interpretation when the model interprets the
  data primitives correctly. Supply injectivity across tags and fields,
  surjectivity if exhaustive, and `Layout.RowsAt` for callbacks and
  defaults. `first_iff` and `compile_iff` then identify the split with
  the first matching clause at one environment. `target_iff` characterizes
  the emitted equation in any target model with the stated reduct, given
  these proofs at every environment of that specialization.
  `Use.step` also requires a resolver whose located heads represent
  these injections, exact row alignment, consistent tuple arities and
  recursive judgments for the scrutinee and all bodies.

The [kernel tests][indexed-tests] link the header above and a constrained
`wrap x = Box (test x)` on both selections. For the HOL4 selection the
datatype's own constructor inverse gives a unique split result at every
width, including zero. For the Isabelle selection a constant method at
Boolean type collapses two distinct inputs. That dictionary refutes
separation. A missing instance and an extra written argument are rejected.

For unnamed families the [replay][priority-run] sends four files to both
printers. Both print the first two. In the box field, HOL4 puts the
length in a comment, while Isabelle prints a type argument. Isabelle
also prints a definition with both kinds of parameter and a member
restricted to positive widths.
The typed checker accepts the mixed header and rejects the restriction
because the header includes zero. The pin's HOL4 printer reports
`Recursive function with nvars` on both numeric definitions. Printer
success supplies no proof that a prover accepts the output.

#### Named case functions

Append the function name after the member list, for example
`pattern_match exhaustive box ''n = [Box] foldBox`. Following the
[pin][indexed-case-pin], the checker reserves a fresh result type.
The scrutinee and result must determine the instance. For every width
the full signature must take the scrutinee, one callback per member
in order, and a final result value only for `inexhaustive`.

Call [`Use.named? r`][indexed-named] with the result type. It transports
the declared symbol and selects its dictionaries from the same locals
and factory table as the members. Failure cannot select an older family.
`Named.Realizes` requires separation and the hit and guarded miss
equations for these operations. Under the data interpretation law,
[`Named.case_iff`][indexed-thms] characterizes the call at one environment.
With `RowsAt`, `compile_eq` identifies it with the decision tree.
`Named.step` emits the call at the original scoped rows. `agree_after`
transports the equation to a target with the specified reduct. Both
need the laws in every environment of this specialization.

The [named test][indexed-named-tests] links two competing vector
registrations and reads an imported match where a binder shadows the
case name. At width two and Boolean result the HOL4 selection satisfies
the case law exactly when the result-class method is identity. Isabelle
selects the plain exhaustive function. The pin also accepts direct
unpacking of `Box x` in `foldBox`. Standard's numeric body checker
declines that pattern. Neither registration nor printing certifies a
function body or native output.

Both routes end the history at the use. They do not infer inverses or
handle later changes of winner, class methods as heads, classes on
lengths or ambiguous tuple groupings. For either source step a closed
pattern view must represent the selected injection in every environment.
Open dictionaries can change that injection. The pointwise laws remain
available when a closed view cannot be justified.

```sh
lake build --wfail +Silmaril.Logic.Lem.Directives.Family.Indexed.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Directives.Family.Indexed.Tests
python3 -B tests/lem/family_priority.py
```

[indexed-named]: ../../../Silmaril/Logic/Lem/Directives/Family/Indexed/Named/Defs.lean
[indexed-named-tests]: ../../../Silmaril/Logic/Lem/Directives/Family/Indexed/Named/Tests.lean
[indexed-case-pin]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typed_ast_syntax.ml#L1304-L1349
[indexed-check]: ../../../Silmaril/Logic/Lem/Directives/Family/Indexed/Check.lean
[indexed-defs]: ../../../Silmaril/Logic/Lem/Directives/Family/Indexed/Defs.lean
[indexed-use]: ../../../Silmaril/Logic/Lem/Directives/Family/Indexed/Use.lean
[indexed-thms]: ../../../Silmaril/Logic/Lem/Directives/Family/Indexed/Thms.lean
[indexed-tests]: ../../../Silmaril/Logic/Lem/Directives/Family/Indexed/Tests.lean
[indexed-pin]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typed_ast_syntax.ml#L1283-L1303

### Other directive boundaries

| Form | What the source rules and the pin establish |
| --- | --- |
| `lem_transform` | [Unrestricted transformations](#checking-refactored-lem-source) have typed expansion and comparison rules. The grammar allows target options but both checkers reject them, even on an excluded target. |
| Function and type rename, `target_sorts` | Renames affect presentation. The [sort adapter](#special-function-formats-and-backend-sorts) checks parameter slots beyond `len`. An actual sort instance or renamed backend symbol still needs interpretation. |
| Fields | [ASCII names and ordinary selector replacements](lem-field-directives.md) have source rules. The pin accepts selected field renames and special field formats. Those forms lack corresponding linker rules. In a one-field record the special format left the projection unchanged, whereas the rename changed the printed field. |
| Indexed or qualified families | [Indexed registrations](#indexed-and-class-qualified-pattern-families) support both unnamed and [named splits](#named-case-functions). Equations concern the selected operations and their dictionaries. |
| Duplicate members | The pin accepted a repeated Boolean head. The typed checker rejects duplicate identities. Two copies of the same nullary constructor would violate separation. |

[priority]: ../../../Silmaril/Logic/Lem/Directives/Family/Priority/Thms.lean
[priority-tests]: ../../../Silmaril/Logic/Lem/Directives/Family/Priority/Tests.lean
[priority-run]: ../../../tests/lem/family_priority.py
[priority-manual]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/language.md#L297-L314
[priority-lex]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1041-L1084
[priority-reg]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L719-L753
[priority-split]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/patterns.ml#L746-L764

## Special function formats and backend sorts

Use [`External.adapter`](../../../Silmaril/Logic/Lem/Directives/Linker/External/Check.lean)
before the generic directive adapter for an ordinary selected subject.
Installation reserves the canonical slot and prepends a note. It preserves
the original runtime and does not install an expansion. Keep specialized
library adapters first for their own primitives. The default generic adapter
still declines unproved formats.

After linking, [`External.Sites.audit`](../../../Silmaril/Logic/Lem/Directives/Linker/External/Sites.lean)
accepts a `CrossTarget.Spine` and returns typed readings of **all** special
function formats and sort declarations, including excluded backends.
`Batch.complete` preserves every original location in source order.
`Batch.unique` excludes repeated canonical slots per target, even through
aliases. Selected sites use the preceding scheduled world. Excluded sites
use `Inactive.Site.atSource` and the same lexical walk as excluded replacements.
This audit is separate from `Spine.checkStrict`. It doesn't decide conflicts
with every other kind of excluded representation.

The [compiler](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2724-L2806)
checks the expressions in a format separately. In
`special "SND (%e,%e)" y x`, the first hole is `y`. Holes can repeat,
have different types, or contain expressions. The declared formals consume
a prefix of the subject's public arrows. The residual type can be a
function. The checker rejects missing names, ambiguous tuple grouping,
duplicate formals, too many formals, an empty format and incorrect hole
counts. A live ordinary symbol is required. The post-link audit also
accepts frozen class qualifications with the exact installed scheme.
A class dictionary is never a source formal.

The [proofs](../../../Silmaril/Logic/Lem/Directives/Linker/External/Thms.lean)
separate three questions.

1. `Format.split_spec` characterizes literal `%e` splitting, including
   adjacent holes. `Inputs.lowered` gives each operand's lowering in
   the original formal context. `Inputs.eval_use` handles substitution
   under caller binders.
2. `Printer.factors?` checks a Core recipe over the holes against the
   saved original by beta conversion and symbol comparison. A successful
   check proves factorization for every type assignment and formal argument.
   Failure is inconclusive.
3. `Inputs.Interprets` requires an external operation at the target,
   declaring module, canonical key, exact text, ordered types, result
   and type assignment. `Printer.sound` combines this with factorization.
   `Sites.TermSite.sound` uses a source law for the chosen dictionary
   values. Neither a missing operation nor compilation of a text fragment
   discharges this law. The environment must justify that the backend
   snippet acts extensionally on hole values without capturing variables.

The compiler [annotates before substituting types](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend_common.ml#L564-L592).
`Sorts.kind_iff` accounts for every original position using the nominal
profile. Mixed heads without a validated order, transparent aliases,
empty names and excess entries are rejected. Wildcards and omitted suffixes
impose no constraint. `Sorts.sound` characterizes denotation by membership
in the named predicates of `SortEnv` and the original carrier, given
`Carriers.Expansion.Agrees`. An unknown named sort cannot be satisfied.

The [kernel examples](../../../Silmaril/Logic/Lem/Directives/Linker/External/Tests.lean)
prove a reordered projection, refute a wrong interpretation and test
positive and negative mixed sort instances. The executable checks also
link a datatype declaration. Replay both selections and compare emitted
fragments with the pin using the commands below.

```sh
lake build --wfail +Silmaril.Logic.Lem.Directives.Linker.External.Tests
python3 tests/lem/external_formats.py /path/to/lem
```

The library replay checks the individual operand types and order at
`Map.insert`, `Machine_word.wordFromNumeral` and `Num.**` (ASCII `numPow`),
and both `Machine_word` sort sites. This finite check supplies no native
operation equations or prover sort instances. Field representations,
numeric function families and pending subjects without live symbols are
outside this interface.

## Original directive operands in a whole development

Import [`Directives.Linker.Whole.Thms`](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/Thms.lean).
The [contract](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/Defs.lean)
fixes the preceding policy target, scope, original node, publication and
actual extension. Each expression occurrence has a nonempty singleton
family over its rigid type parameters. Evaluation quantifies over **all**
pointed assignments to those parameters. An empty expression list still
requires a header derivation.

| Installation | Required evidence |
| --- | --- |
| Administrative effect, signed ASCII spelling, carrier substitution or unavailable slot | The existing declaration rule and the identity extension with its exact publication |
| Sorts or special function format | A selected, scoped proposal and the canonical reservation, either local metadata or a fresh component note |
| Special operands | A live public scheme, the frozen class prefix when qualified, and a checked term for every written hole in order |
| Preferred replacement or simple source template | The original target, name, binders and destination, the issued body and its entire scheme, and a tree for the original RHS |
| Preferred infix operator | The exact resolved replacement and a supplied combinator or Boolean token meaning |

Use [`Whole.builtin`](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/Read.lean)
with `Config` holding the selected policy, composed hooks and relevant
components or carrier equations. Its `install` callback composes via
`Reconstruction.Whole.ReaderAt.union`. `reader` accepts another expression
alignment and reader. `certify?` checks that every chosen tree emits its
specified term and satisfies the alignment. `law` ties those very trees
to the installation. `ReaderAt.covers` applies only after checking **all**
selected jobs, including ordinary definitions, claims and other installers.

- `bijective` gives unique expansion of every admitted incoming model.
  These transitions introduce no fresh primitives. An added inline symbol
  is a definition. A preferred expansion cannot change a primitive's value.
- `eval_after` uses one final model, retracted along the actual extension.
  Its reduct must realize the data, list and expression form laws.
  `runtime` discharges them for the built-in reader across any continuation.
  `goal_realized` supplies the premise of `Whole.GoalTree.targets`.
- `template_value` applies precisely the declared formal prefix. It
  retains the residual type and leaves applications inside the written
  RHS intact, including the negation in [Bool](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem#L21-L23).
  `replacement_value` identifies the result with the saved symbol in
  the designated runtime. Other models need that symbol equation.
- `special_use` supplies the original tree meanings in order to the
  operation at the exact target, scope, key, text and instance. Missing
  operations stay missing. The preceding section gives the separate
  backend, subject and sort premises. A reservation retains the original
  syntax but need not store operand terms. The reader reconstructs and
  checks those terms at the cut. It claims no uniqueness of hole typing.

The [kernel tests](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/Tests.lean)
cover both selections, reordered holes, preferred bodies, polymorphic
quotation, an imported inline with a datatype, and same-typed mutations.
The [pinned replay](../../../tests/lem/external_formats.py) checks the
ordered installation lines of Function, the non-value jobs of Bool and
all selected formats and sorts in the configured union. Excluded formats
and sorts have no installation. `External.Sites.audit` checks them at
the original cuts.

This is partial proof search. Simple bindings require unannotated
variable formals. The prefix must have unambiguous tuple grouping.
Dictionary-taking ordinary replacements, sized templates, field and
pattern families, specialized library bodies such as Bool.xor, and
uninterpreted foreign syntax require other evidence. A successful
site check does not certify the rest of the union or generated native
files. In particular the quotation reader knows the four combinators
and the Boolean truth conditions, without assigning arbitrary snippets
the meanings of the functions they replace.

```sh
lake build --wfail +Silmaril.Logic.Lem.Directives.Linker.Whole.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Directives.Linker.Whole.Tests
python3 -B tests/lem/external_formats.py /path/to/lem
```

### Library headers and printed word types

Compose [`LibrarySites.reader`](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/LibrarySites/Read.lean)
with `Whole.builtin` or another `ReaderAt` via `ReaderAt.union`.
Supply the policy target equation and `P.Realizes D` for the chosen
word profile and prepared type model. `Standard.Prepared.machine`
supplies the latter even when other adapters extend the policy.

The [header rules](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/LibrarySites/Defs.lean)
require the identity transition and the exact publication. A termination
request must resolve to a function of positive arity. It gives no termination
evidence. The two word module renames require their original module and
destination. A numerical warning requires both the scoped unavailable
signature and a vacant runtime key. The header entails that there are
zero written expression operands. `Header.bijective` gives unique extension
of every admitted primitive assignment.

For a [Machine_word](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem)
type representation, `carrier_at` recovers the original syntax, owner,
visible nominal head, ordered formals and interpreted operator.
[`spelling_iff`](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/LibrarySites/Thms.lean)
characterizes the existing `Word.typeRepOK` check on HOL4 and Isabelle.

| Source form | Printed head | Pointed carrier in `table P` |
|---|---|---|
| `mword 'a` | HOL4 `words$word` or Isabelle `Word.word`, applied to the same `'a` | `BitVec (P.width a)` with zero |
| `itself 'a` | `itself` applied to the same `'a` | `Unit` |
| `tyN` with an admitted release width | Canonical decimal `N` with no arguments | `Word.index N` |

One partial table fixes the operator for every occurrence of a backend,
token and arity. `Carrier.agrees_iff` characterizes the entry required
of another table. `Carrier.Agrees.inst` specializes it under substitution.
`Carrier.Agrees.after` preserves it across any later extension.
`wordAt_width` evaluates both printed operators in `mword tyN` to
`BitVec N` with zero. `wordAt_transport` needs agreement on just these
two entries. These are laws for a **chosen carrier interpretation**.
Native import resolution, a representation relation for a differently
encoded carrier, Isabelle `len` membership and the meanings of printed
word operations require their own evidence.

The [kernel tests](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/LibrarySites/Tests.lean)
link an importing client on both selections and reject changes to the
target, token, width, bound variable, owner, request and publication.
The replay compares the ordered, located declarations in each parsed file
with the issued jobs. It checks 147 HOL4 and 102 Isabelle administrative
directives and 314 word type printers per selection in the configured
29-root union. It requires the word reader itself to justify each carrier.

```sh
lake build --wfail +Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Tests
python3 -B tests/lem/external_formats.py /path/to/lem --inventory /tmp/directives.tsv
```

### Selected external requests in Whole

`Bundle.component` already includes the library printer checks.
For a custom bundle, add the [printer callback](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/Printers/Read.lean)
using the Standard component and the active hooks of the containing
policy. Keep the other callbacks for interpreted expressions, type
declarations and specifications.

```lean
open Silmaril.Logic.Lem Elaboration Reconstruction.Whole

example {t : Surface.Target} (p : Standard.Prepared t) {r : Rules}
    (inc : Component p.rules r p.types) (hooks : Hooks (some r) p.types)
    (B : Bundle (some r) p.types) : Bundle (some r) p.types :=
  B.union (.ofInstall (Directives.Linker.Whole.Printers.reader p inc hooks))
```

The [contract](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/Printers/Defs.lean)
requires the original declaration at the head of the remaining block,
the actual authorized transition and publication, and a matching
`Entry`. Its law fixes the plan and each operand tree. The identity
steps leave the runtime alone. The three HOL4 ordering replacements
change the preferred expansion only. `ordering_value` derives their
meaning in any assignment by comparing the saved code with the actual
constructor of the declared variant. `bijective` preserves primitive
assignments for every case.

| Original form | Evidence at the declaration |
|---|---|
| Backend import group | Selected module, exact ordered names and matching publication |
| Type printer | Scoped source application and scheme, backend head, literal width if present, implicit or explicit formals |
| Operator or replacement | Canonical key, public scheme including any frozen class profile, fresh publication, declared formal prefix and residual type |
| Num comparison default | Pending specification, instance of a vacant reference and immediately following selected override |
| Unimplemented Set extremum | Existing qualified extremum check, exact printer and vacant value and family slots |

The last two cases supply **no runtime value**. A foreign printer for a
live function likewise leaves its ordinary implementation intact.
An import request provides no evidence that a native theory exports
a given symbol. Qualified operations still require the dictionaries
for the particular use.

The [operand reader](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/Printers/Operands.lean)
reconstructs applications, pairs, parentheses, annotations and a
single restricted binder. The range is read in the outer context and
the Boolean test under the fresh variable. It reads source subterms
with the guarded reader at the cut. Intermediate type hints for nested
applications specify typed requests. They do not infer the signature
of an external language.

The [interpretation laws](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/Printers/Thms.lean)
separate several obligations.

* `TypeRequest.Agrees` asks for a carrier interpretation at the exact
  target, token, literal and arity. Agreement transports under
  substitution and later extensions. Num's float placeholders share
  a token on each target. No float interpretation is supplied.
* `Operations` is a single partial table indexed by target, token and
  ground type. An operator requests its full public type. A replacement
  requires all entries in its tree, including empty printed heads.
  `Template.local_value` proves independence from all other entries.
  `app_value` composes calls. `source_value` and `Template.after` use
  the same preceding primitive assignment. `Template.call` needs
  realization of the emitted forms and a successful syntax comparison
  after beta reduction against the open body. It covers arbitrary
  caller substitutions.
* [Machine_word lines 24–26](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/machine_word.lem#L24-L26)
  refer to the quoted type `itself` before the source type is declared.
  The binder comes from the preceding `val`. `Size.table` supplies both
  heads and witnesses for every ground instance of a chosen width
  profile. `Size.implements` needs the realized Word symbol, the
  witness and the local width equation. Actual HOL4 dimensions,
  Isabelle length classes and imported token provenance require their
  respective model or readback proofs.

The pinned union regression requires all 806 HOL4 and 759 Isabelle
non-field directives outside pattern families, all 17/9 backend import
groups and all eight deferred inlines per target. It compares the
ordered declarations against the parsed inputs and checks identity
inline jobs in the schedule. The optional TSV records each match.
These finite results certify the indicated forms at their jobs.
Completing the entire linked development also requires all other jobs.
The [kernel tests](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/Printers/Tests.lean)
cover both selections, missing operation entries and altered declarations.

```sh
lake build --wfail +Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Directives.Linker.Whole.Printers.Tests
python3 -B tests/lem/external_formats.py /path/to/lem --inventory /tmp/directives.tsv
```

### Selected example printers in Whole

For the HOL4 **Cmm policy only**, import the
[Cmm reader](../../../Silmaril/Logic/Lem/Directives/Cmm/Whole/Read.lean)
and place it first. The generic library reader can already return an
open request for a printer on a live symbol. The first successful
reader supplies the evidence retained by `Bundle.union`.

```lean
open Silmaril.Logic.Lem Elaboration Reconstruction.Whole

example (p : Standard.Prepared .hol) {r : Rules} (inc : Component p.rules r p.types)
    (B : Bundle (some r) p.types) : Bundle (some r) p.types :=
  (Bundle.ofInstall (Directives.Cmm.Whole.reader p inc)).union B
```

The [contract](../../../Silmaril/Logic/Lem/Directives/Cmm/Whole/Defs.lean)
requires the original located quotation, canonical subject, publication and
transition. Each single operand requests the **public** type in the same
partial operation table as the library printers. A request can be impossible.
The [laws](../../../Silmaril/Logic/Lem/Directives/Cmm/Whole/Thms.lean)
distinguish four [original sites](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L130-L153).

| Line | Transition and interpretation |
|---|---|
| 132 | Identity. Check the preceding `strict_total_order_over` body and the frozen Eq, SetType prefix. The HOL4 `strict_linear_order` takes the relation first. `order_missing` rules out supply at Boolean elements from any table restricted to that signature. Even a swapped call can disagree on reflexivity. |
| 144 | Identity. Check `finite_prefixes` and the SetType, Eq prefix. Given realized membership and finiteness, `prefixes_iff` characterizes agreement by finiteness of the full predecessor set of each member. |
| 149 | Definition. Check the pending `countable` signature, vacancy and exact added Core formula for an injection into the naturals. |
| 153 | Definition. Check the pending `minimal_elements` signature, vacancy and exact added formula excluding a distinct predecessor in the given set. |

`bijective` proves unique extension of admitted models at all four
steps. For the last two, `linked` gives the original Core equation at
the final public key in every admitted interpretation, using the reduct
to the preceding primitives. With the designated data and set codecs
and full quantification, `set_iff` equates agreement of a supplied
operation with its mathematical predicate at the given instance.
The [cross-target counterexamples and native checks](#cmm-set-operations)
still apply. The [HOL4 regression](../../../tests/lem/cmm_order.py)
checks the rejected Boolean caller. The three type substitutions
at lines 189, 193 and 197 use the abstract carriers already supplied by
`Bundle.directiveConfig`.

[BitwiseCompatibility](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/bitwiseCompatibility.lem#L18-L44)
has four direct Isabelle quotations and three shifts. For each shift
`Printers.reader` requires the Word catalogue's key, scheme and template,
plus the [original application tree](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/Printers/Unsigned.lean)
and the two formal slots. The empty quotation contributes no printed
characters. Its semantic rule applies the infix operator to the first
word. The second word passes through `unat`. This reader accepts the
shown parentheses and alpha-renamed formals. It declines other groupings.
`Unsigned.implements` needs the realized 32-bit Word symbol and the three
local operation equations. `Unsigned.table_eqs` exhibits one partial table
for all three shifts. The [PPC client test](../../../tests/lem/ppc.py)
checks emitted right shifts with both argument orders.
Resolving these names in a generated Isabelle theory
is a separate obligation. No HOL4 shift implementation is inferred.

The optional [example audit](../../../tests/lem/directives/Examples.lean)
compares the selected declarations in all 12 example roots with the
issuing jobs in their original compiler-reported import closures. It
checks all seven HOL4 Cmm directives and all seven Isabelle bitwise
directives, including token, scope, dictionary and argument mutations.
Together with the library run this accounts for directive demand in
the 42-root checkpoint. Transform is a rejected library root.
These counts concern distinct source occurrences. They do not give
a kernel proof for the entire corpus, establish arbitrary native imports,
or discharge every job in each closure.

```sh
lake build --wfail +Silmaril.Logic.Lem.Directives.Cmm.Whole.Tests
lake env leanchecker --fresh Silmaril.Logic.Lem.Directives.Cmm.Whole.Tests
python3 -B tests/lem/external_formats.py /path/to/lem --examples --inventory /tmp/directives.tsv
```

## Checking a native replacement at a use

[`Readback.sites`][native-sites] inventories original foreign type and
term declarations for any selection of destinations. Start with
[`selected b`][native-check] to inspect a linked target. It keeps every
native installation, even one already interpreted by the source linker.
`Site.original` recovers the exact source declaration, including its span.
`selected_iff` proves coverage by owner and declaration node. These
lists are independent of Standard's list of unresolved printer jobs.

1. Supply [`Names`][native-rules] for the output environment. It maps
   tokens at a target and ground type to qualified kernel names. Its type
   entries give the tags exported by the native reader. Both maps default
   to no interpretation.
2. `Site.term?` checks lexical resolution, canonical lookup, the source
   instance, and a typed candidate against the operands. `Written` and
   `Abstracts` check applications, parentheses and the indices of the
   original formals under lambdas. Each quoted occurrence must resolve
   uniquely by qualified name and ground type. Infix representations can
   name a bare operation. `Site.type?` checks an ordinary nominal head
   and its arguments in order, including implicit arguments of a bare
   constructor. It reads the entire native type. The two Core types can
   differ.
3. Supply the **remaining semantic obligations** for this particular
   instance. A type needs a bijection between the two interpreted
   carriers. For a function, [`AgreesAt`][native-laws] concerns the given
   prefix of actual arguments, and `all_iff` characterizes first-class
   agreement. [`transport_iff`][native-client] allows distinct carriers,
   environments and binder counts. `TermUse.program` takes argument
   programs and the operation law on their reachable inputs. Its result
   composes with the existing [ground client][ground-client] through
   application and abstraction. `Program.checked` rechecks both terms.
4. In common coordinates, [`certify?`][native-imports] compares the
   canonical source implementation from the linked history with the
   source side of an existing `Emitted.ClaimTable`. The table's proved
   operation law yields `Import.agrees`. `Import.transfer` uses a
   dependency schedule for the references in the native template to
   switch models. `Import.row` feeds the same ordered checker in an
   enclosing [`Expanded` comparison][native-expansion]. The latter
   must reconstruct the actual decoded output as well as the source.

The fields and token dictionary require provenance from the selected
native environment. The [batch checker](#qualified-native-declarations)
below checks a dictionary against separate signature and expression
readbacks. The operation law remains a semantic obligation. Unknown tokens, foreign annotations, special formats,
indexed heads and general type expressions have no automatic discharge.
The full syntax stays in `sites`. A successful check at one instance
does not retire the other instances or the sites of another target.
There is no execution of foreign code or change to linker policy.
The [word](https://github.com/hiloopai/silmaril-lean/pull/11199) and
[generated HOL4 client](https://github.com/hiloopai/silmaril-lean/pull/11218)
developments retain their respective native interpretations.

### Two original comparisons

* [Maybe][native-option] links the [option declarations][maybe-ctors]
  and [eliminator][maybe-cases] to the Boolean instance of `maybe_3`.
  HOL4 takes the scrutinee first. Isabelle takes it last. In the linked
  layout, `present_eq` and `elim_eq` cover every Boolean payload, branch
  and scrutinee. `remaining` computes exactly Boolean equality and
  negation after the two replacement rows. `refutes` changes the
  interpretation of only the constructor to always return None.
  This countermodel violates the constructor law. Neither native kernel
  uses that interpretation. `Certificate.observation` also supplies the
  existing HOL4 and Isabelle/HOL model theorems.
* [Fractions][native-fraction] checks both ordered applications in
  [Num][frac-source]. The native reader uses the `Num.integer`
  coordinate for `int`. The tests keep `Num.int` distinct and use
  the integer bijection at the original type sites. Isabelle's
  `Fract` agrees everywhere. With independent HOL4 reciprocal choices
  `s` and `t` at zero, `rat_cons n d` agrees exactly when
  `d ≠ 0 ∨ (n : Rat) * s = t`. Both choices zero give agreement on
  every call. Both choices one disagree at `n = d = 0`.
  This result uses the [signed fraction laws][fraction-model] and
  an exact linked excerpt.

```sh
R=Silmaril.Logic.Lem.Directives.Readback
make check CHECK_TARGETS="+$R.Tests"
lake env leanchecker --fresh "$R.Tests"
python3 -B tests/lem/directive_readback.py --hol4 "$HOLDIR"
```

The optional [two-kernel replay][native-replay] uses the prerequisites
and exporters of the [structural comparison](lem-verified-targets.md).
It fetches the Lem pin, links all four original files, checks the
three sites and compares the complete proposition before checking the
entire Maybe block below. Both targets reject
changing only the discarded default. The full-file driver runs the
proof-producing checker. The [kernel regressions][native-tests] also
reject a permutation of equal-typed arguments, an empty name table,
an ambiguous kernel identity and surplus type fields.

[native-rules]: ../../../Silmaril/Logic/Lem/Directives/Readback/Defs.lean
[native-check]: ../../../Silmaril/Logic/Lem/Directives/Readback/Check.lean
[native-laws]: ../../../Silmaril/Logic/Lem/Directives/Readback/Thms.lean
[native-client]: ../../../Silmaril/Logic/Lem/Directives/Readback/Client.lean
[native-imports]: ../../../Silmaril/Logic/Lem/Directives/Readback/Imports.lean
[native-option]: ../../../Silmaril/Logic/Lem/Directives/Readback/Options.lean
[native-fraction]: ../../../Silmaril/Logic/Lem/Directives/Readback/Fractions.lean
[native-tests]: ../../../Silmaril/Logic/Lem/Directives/Readback/Tests.lean
[ground-client]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Ground/Client/Defs.lean
[native-expansion]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Native/Operations/Thms.lean
[fraction-model]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Fractions/Thms.lean
[maybe-ctors]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L15-L32
[maybe-cases]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L83-L96
[frac-source]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L1487-L1491
[native-replay]: ../../../tests/lem/directive_readback.py

### Qualified native declarations

[Readback.Provenance][queries] checks a table against two different
inputs from a generated theory. The first records how a quoted token
resolves in that theory, including the kernel name, the ground type
and the polymorphic declaration. The second contains the complete
elaborated propositions. Every query must occur in a proposition,
and every ground table entry must have a query. Repeated occurrences
are welcome. Duplicate routes, unresolved imports and changing just
the theory part of a name fail the check.

| Pinned [Maybe][maybe-source] | Selected type and term sites | Distinct constant instances | Occurrences in 23 closed assertions |
| --- | --- | ---: | ---: |
| HOL4 | 19, 24, 29, 91, 108, 121, 162, 185 | 11 | 94 |
| Isabelle/HOL | 20, 26, 31, 90, 164, 183 | 9 | 100 |

The [HOL4 observer][sig-hol] runs before exporting
`lem_maybeAuxiliary`. The [Isabelle observer][sig-isa] reads tokens
in the context of `Lem_maybeAuxiliary`. Both export the type operator
and its arity and query each constant's declaration independently of
its Boolean instance. They number scheme parameters by first occurrence.
`Profile.instantiated` proves that reordering the parameters and
inversely reordering their arguments preserves the instantiated type.
This matters for the two eliminators. The probes also include identity,
negation and the two distinct instances of equality.

**What Lean checks.** A [`Batch`][query-laws] compares the declaration
rows, enforces a common generated theory and covers the ordered closed
claims of the source owner. `origin_iff` characterizes the entire
import table by witnessed uses. `unique_query` and `repeated` identify
the full queried and decoded references, respectively. `replacement`
recovers the original scoped directive and the origin of each quoted
constant through applications and binders. `carrier` connects the
source type directive and its ordered arguments to the qualified
type row and a ground occurrence. This check requires the carrier
to occur as an entire import type, as it does for Nothing.

[Maybe.links?][site-links] checks the type and every selected operation
in order. It compares the original source bodies with the table
implementations. A second proved beta reduction handles the partial
application in `Maybe.map`. [Certificate.classify][batch-laws]
separates site uses from the four supporting imports. `aligned` and
`equations` characterize agreement with a candidate model by
constructor and primitive agreement plus the checked operation
equations. `schema` relates each reported specialization to the
polymorphic option model. `value` transports entire closed propositions.
The option coordinates come from the linked datatype layout.

* On [HOL4][batch-hol], `jointSites` uses the existing joint model.
  [`Profile.declared`][visible] additionally checks the qualified type
  operator and the full schemes in a supplied signature. It excludes
  only the explicitly listed logical instances in the Maybe application.
  [`Certificate.exact`][sig-model] identifies the lowerer's actual
  instance, including its substitution, under any binder. `exactSites`
  constructs a separated signature and a standard model for this block
  passing both checks. A [regression][sig-tests] demonstrates that a
  Boolean-only identity at the same qualified name passes ground
  lookup and fails the scheme check.
* On [Isabelle/HOL][batch-isa], `exactSlot` identifies the unique
  specialization in the joint table. `jointSites` uses one carrier
  equivalence and the aligned operations of that table in the
  existing Isabelle/HOL model.

**What remains external.** The native kernels and ML observers supply
the literal declaration and proposition fields. Lean proves facts
about those fields and the exact linked source. The models constructed
in Lean witness agreement in a chosen environment. They do not identify
the entire installed prover theory or certify the exporter or the Lem
compiler. In particular, the Isabelle slots are ground specializations.
The underlying four-file replay also proves four polymorphic claims.
The new site certificate covers the Boolean instances in the closed
Maybe block. No law for an unobserved specialization follows from it.

The default replay runs the proof-producing checker. For an independent
kernel derivation on the original strings, retain the local modules
from the [existing paired replay][emitted-pair] and run both commands
in the same checkout. Choose new output directories. The second
command checks the freshly generated target, all 54 claim rows and
the four source strings against the paired modules. It kernel-checks
[the original sites][literal-sites], [the signature and occurrences][literal-rows],
[the combined certificate][literal-batch] and both model results,
and audits their axioms. The full source proofs can take tens of
minutes and require substantial memory.

```sh
R=Silmaril.Logic.Lem.Directives.Readback
make check CHECK_TARGETS="+$R.Tests +$R.Provenance.Tests"
lake env leanchecker --fresh "$R.Provenance.Tests"
python3 -B tests/lem/emitted.py --kernel-maybe --hol4 "$HOLDIR" --isabelle --out /tmp/paired
python3 -B tests/lem/directive_readback.py --hol4 "$HOLDIR" --paired /tmp/paired --out /tmp/sites
```

[queries]: ../../../Silmaril/Logic/Lem/Directives/Readback/Provenance/Defs.lean
[query-laws]: ../../../Silmaril/Logic/Lem/Directives/Readback/Provenance/Thms.lean
[site-links]: ../../../Silmaril/Logic/Lem/Directives/Readback/Provenance/Maybe.lean
[batch-laws]: ../../../Silmaril/Logic/Lem/Directives/Readback/Provenance/Batch.lean
[visible]: ../../../Silmaril/Logic/Lem/Directives/Readback/Provenance/Signatures.lean
[sig-model]: ../../../Silmaril/Logic/Lem/Directives/Readback/Provenance/Grounded.lean
[sig-tests]: ../../../Silmaril/Logic/Lem/Directives/Readback/Provenance/Tests.lean
[sig-hol]: ../../../tests/lem/directives/signature.sml
[sig-isa]: ../../../tests/lem/directives/Signature.thy
[batch-hol]: ../../../tests/lem/directives/HOL4Sites.lean
[batch-isa]: ../../../tests/lem/directives/IsabelleSites.lean
[literal-sites]: ../../../tests/lem/directives/SiteLinks.lean
[literal-rows]: ../../../tests/lem/directives/QueryRows.lean
[literal-batch]: ../../../tests/lem/directives/LinkedSites.lean
[emitted-pair]: ../../../tests/lem/emitted_structural.py
[maybe-source]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem

## Source type substitutions

Use [`Carriers.prepare`](../../../Silmaril/Logic/Lem/Directives/Linker/Carriers/Prepare.lean)
for an initial file with abstract type declarations and selected Lem
type replacements. `Carriers.prepareBlock` takes a datatype ledger
and lexical scope for clients with prepared imports. Pass the original
files to `linkFilesWith` using `q.rules t`, `q.groups.types` and
`(q.adapter t).hooks` on the resulting preparation. For larger
policies compose `Carriers.adapter t q.bindings` before the generic
directive adapter. This is an optional allocation policy.

A single fresh opaque declaration must have exactly one selected
source mapping in the adjacent block of representations for that
name. The RHS can use distinct rigid type parameters, built-ins and
previously allocated types. Bind the new head to the interpretation
of that RHS, preserve the preceding datatype allocations and protect
the new head on every subsequent step. The actual linker rechecks
both operands in their original scope and compares the saturated
types against the binding. Source typing remains nominal, even
when two abstract types have the same carrier.

[`Carriers.linked`](../../../Silmaril/Logic/Lem/Directives/Linker/Carriers/Thms.lean)
recovers the operands and their pointed-carrier equality for every
assignment in the development's final model, given a source occurrence
and target selection. `EqualAt.subst` specializes the parameters and
`EqualAt.inContext` permits simultaneous replacement inside any Core
type. This constructs a model of abstract types. It does not establish
equality in other models or authorize changing an existing datatype.
Foreign type strings, length parameters, recursive substitutions and
forward dependencies are excluded.

### Applying type mappings in Core

After checking the source, use
[`Carriers.Expansion.table q.bindings`](../../../Silmaril/Logic/Lem/Directives/Linker/Carriers/Expansion/Types.lean).
It expands the RHS of each selected mapping using the older mappings,
then substitutes the rewritten arguments at each occurrence. Unlisted
heads retain their numeric indices. `selected` and `unlisted` give
these exact syntax equations. `type_subst` proves that the
result commutes with instantiation of a polymorphic scheme.

With `open Directives.Linker.Carriers` and a development `b` over
`q.groups.types`, the following expressions translate a typed body
with no free term variables and interpret its globals.

```lean
let r := Expansion.table q.bindings
let out := Expansion.term r (Δ := Fin.elim0) (fun i => i.elim0) body
let M := Expansion.model (Expansion.linked q b) b.world.runtime
out.value M
```

[`term`](../../../Silmaril/Logic/Lem/Directives/Linker/Carriers/Expansion/Defs.lean)
preserves binder positions and rewrites lambda domains, global schemes
and every type argument. For open terms choose `Δ i := Expansion.type r (Γ i)`.
The resulting fragment keeps the original symbol **and scheme** even
when two schemes now have identical bodies. `ref_original` recovers
that pair. Type arguments at different instances can coincide after
expansion. The source namespace and source typing are unchanged.

[`Expansion.linked`](../../../Silmaril/Logic/Lem/Directives/Linker/Carriers/Expansion/Thms.lean)
derives carrier agreement from the prepared bindings, including in a
larger policy over the same model. `eval` proves equality of values up
to the carrier equality for every type assignment and corresponding
local environments. `env` constructs the translated environment.
`eval_inline` first applies the capture-avoiding term templates and
requires `Inline.Represents` for the primitive instances. For definition
batches `Inline.represents_definitions` supplies this premise.

The [target proofs](../../../Silmaril/Logic/Lem/Directives/Linker/Carriers/Expansion/Targets.lean)
give equivalence for open equations on independent HOL and Isabelle/HOL
models with `ToHOL.Representation` for the **expanded** operands.
`hol4` gives equivalence for the universal closure of a Boolean term
in the induced family. The [tests](../../../Silmaril/Logic/Lem/Directives/Linker/Carriers/Expansion/Tests.lean)
run two rewritten client functions with equal target schemes and
opposite results. A counterexample rules out carrier agreement in
an arbitrary model. This pass allocates no printer names.

```sh
E=Silmaril.Logic.Lem.Directives.Linker.Carriers.Expansion
make check CHECK_TARGETS="+$E.Tests +$E.Targets"
```

The corpus test links the unchanged
[Cmm.lem lines 174–197](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L174-L197)
on HOL and OCaml. Those six sites are all the non-quoted type
representations in the parsed corpus. They use the earlier variant
declarations and the scalar library's string carrier. The third
subject is `cvalue`, whose RHS in the original is `location_hol`
or `location_ocaml string`. The test checks both the stored RHS and
the expansion of each saturated head against these exact choices.
The remainder of Cmm.lem and the behavior of external backends are
outside this test.

## Cmm set operations

[Cmm lines 147–153](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L147-L153)
select the ordinary definitions only for OCaml, Coq, Isabelle and TeX.
HOL4 has no ordinary definition at either name. The two unqualified
foreign tokens refer to different operations from the Isabelle stubs.

| Name | Isabelle body | HOL4 meaning | Exact condition for equal results |
| --- | --- | --- | --- |
| `countable s` | `true` | [Injection on `s` into the naturals](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/pred_set/src/pred_setScript.sml#L8396-L8398) | `s` is countable |
| `minimal_elements s r` | `s` | [Members of `s` with no **distinct** predecessor in `s`](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/pred_set/src/set_relationScript.sml#L1253-L1256) | Every edge of `r` within `s` is diagonal |

With `open Silmaril.Logic.Lem`, use
[`Directives.Cmm.adapter p`](../../../Silmaril/Logic/Lem/Directives/Cmm/Adapter.lean)
for a HOL4 Standard plan `p`. Use `Cmm.extend p std base` with a larger
adapter and the component `std : Component p.rules r p.types`.
After composition, transport `std` through the right component of the union.
Each installation requires the local pending polymorphic signature, exact
primary and backend token, no formals, and a fresh, unlocked key. Default
Standard rejects these sites. The adapter also rejects them without full
quantification. It retains both sites in the foreign obligation inventory.

[`checkHOL? p std b op` and `checkIsabelle? b op`](../../../Silmaril/Logic/Lem/Directives/Cmm/Linked.lean)
recover the selected declarations and compare the final canonical bodies
using the world's symbol comparator. `Equation.same` applies at any type
instantiation under binders. [`body_law`](../../../Silmaril/Logic/Lem/Directives/Cmm/Thms.lean)
derives the HOL4 formulas from the set codec, data operations and full
predicate quantification, including quantification over functions to
naturals. The [comparison theorems](../../../Silmaril/Logic/Lem/Directives/Cmm/Comparison.lean)
use a common element type and separately represented sets. They include
counterexamples on the powerset of the naturals and on two ordered Booleans.
For the [`well_formed_threads` conjuncts](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L731-L746),
injection by action identifier suffices. Standard's byte strings are
countable. Interpreting the source `inj_on` this way requires the equality
methods on identifiers and actions to reflect equality.

The [native replay](../../../tests/lem/cmm_printers.py) checks the exact
source excerpt used by the [Lean kernel fixture](../../../Silmaril/Logic/Lem/Directives/Cmm/Examples.lean)
and hashes the actual compiler output. It builds the whole HOL4 theory,
porting only the ML dynamic flag call (once in Cmm, on `apply_tree`).
The [HOL4 proof](../../../tests/lem/directives/cmmPrintersScript.sml)
checks which theories own the two constants inside the exported equations.
It proves that **all** sets of the generated HOL4 `action` type are
countable. It also constructs a well-formed thread with two sequentially
consistent fences. At the empty prefix, its [`fringe_set`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L782)
omits the later fence. The Isabelle stub would retain both. The pinned
Isabelle emitter stops at line 142 on an unrestricted comprehension.
Only the focused Isabelle output is checked here. The two kernels
establish their own results independently. This does not certify the
whole Cmm translation or prove the rest of its claims.

```sh
make check CHECK_TARGETS=+Silmaril.Logic.Lem.Directives.Cmm.Tests
# Requires a built HOL4 checkout at b92a6db59ff2b41870fb3481adec0323bdb8803f
# and the OCaml build dependencies of pinned Lem.
python3 -B tests/lem/cmm_printers.py --hol4 "$HOLDIR"
```

## Names and compile messages

Use [`Directives.Linker.Output.ofBuild`](../../../Silmaril/Logic/Lem/Directives/Linker/Output/Check.lean)
on the `development` of a checked source link. It works with any
composed policy. The result carries `Records` for the original files
and the installation jobs in reverse order. Unsupported presentation
components, invalid ASCII spellings and duplicate module renames are
diagnostics. Duplicate detection spans independent importing clients.
Use `linkAfter` to retain earlier files in the build. A bare initial
registry contributes no history.

- `Output.read rows.val subject` returns all four settings at the
  canonical key. The latest explicit setting of each kind wins.
  Signature spellings are defaults on all targets, including
  [class methods](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2270-L2279).
  A method spelling does not establish availability. Automatic and
  manual termination settings carry no proof of termination.
- `Output.identifier rows.val t subject useAscii` gives the qualified
  path and whether an ASCII alternative was used. That alternative takes
  priority over a rename when requested and suppresses infix notation.
  Each [module prefix](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend_common.ml#L373-L440)
  is resolved at its original path. [HOL and Coq](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend_common.ml#L254-L270)
  lowercase the [initial run of ASCII capitals](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/util.ml#L291-L311).
  HOL changes hyphens to underscores. `Output.openName` handles
  [same-directory source opens](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend_common.ml#L299-L323)
  and adds `Theory` for HOL. Use the build's target for both calls.
  The paths precede abbreviation, escaping and backend name allocation.
  They can collide. Foreign imports and Isabelle session paths are separate.
- `Output.warnings rows.val used` emits one latest message per used key.
  The caller supplies canonical keys from the selected output modules
  before expansion. Lem's [entity traversal](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typed_ast_syntax.ml#L1100-L1197)
  includes definitions and specifications as well as uses.
  The [warning pass](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L254-L264)
  consults messages for these keys. This API does not collect keys or
  validate the text. For example, [List_extra.lem](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list_extra.lem#L99-L113)
  attaches a later message about `nth` to `foldl1`.

The [proofs](../../../Silmaril/Logic/Lem/Directives/Linker/Output/Thms.lean)
cover both kinds of input. `spelling_iff` identifies exactly the written
signature aliases. `signature_recorded` and `recorded` give history
membership from a source occurrence, even when a newer setting shadows
it. `update` agrees with the source-order processor, and `other`
isolates distinct subjects. `modules_append` and `identifier_value`
specify prefix composition and ASCII precedence. `warning_iff` characterizes
membership by use and the absence of a newer message for that key.
`warning_origin` traces the reported text back to an active source
declaration and its lexical resolution.

## Processing a parsed declaration

[Selection and data](../../../Silmaril/Logic/Lem/Directives/Defs.lean) ·
[Operand checks](../../../Silmaril/Logic/Lem/Directives/Check.lean) ·
[Installation](../../../Silmaril/Logic/Lem/Directives/Process.lean) ·
[Core adapter](../../../Silmaril/Logic/Lem/Directives/Elaborate.lean) ·
[Theorems](../../../Silmaril/Logic/Lem/Directives/Thms.lean) ·
[Parsed examples](../../../Silmaril/Logic/Lem/Directives/Tests.lean)

The entry point is `Silmaril.Logic.Lem.Directives.prepare`. A
[file linker](lem-elaboration.md) can call it at each declaration as follows.

1. Supply a `Resolver` for the visible scope, the current module key and
   the located `Surface.Decl`. Include any just-declared symbols. Keep
   component boundaries and distinguish fields from functions. The adapter
   `resolver w ns` handles existing values and modules. Every qualifier in
   a directive denotes a module, even if a value has the same spelling.
   Pending signatures, instance implementations and type constructors need
   entries from the caller. The arity counts curried domains after expanding
   abbreviations, or type and length parameters for a constructor.
2. For each returned update, publish `Update.alias?` in the declaring
   scope after checking for clashes. It points to the original identity.
   Do this independently of target filtering. Ordinary declarations and
   nested scopes still belong to the linker.
3. Replay updates in source order with `collect t subject updates`, or
   apply `Slot.install` incrementally for each destination. Keep the
   declaration-site context for elaboration. `install_inactive` proves
   unrelated updates leave a slot unchanged. `install_admin` proves
   that successful administrative updates leave its obligations unchanged.
4. Check a selected term template with `Template.check` before later
   bindings can shadow names. The result contains the source expression,
   a Core term and the linker's `Lowers` derivation. For a fresh declaration
   use `Template.Checked.definitions` and `Template.Checked.eval`. For an
   existing value use `Template.checkExisting` with the canonical key and
   signature. Its result certifies the symbol lookup and exact scheme.
   **Replacement still needs an equation** relating that symbol to the body.

This lower-level API enumerates obligations across all targets. The file
adapter above discharges a subset for one selected target.

### Selection and effects

The reference is [Lem at 3802cb0](https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd).
Compare its [target sets](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L120-L172),
[display and rename lists](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typed_ast.ml#L343-L363),
[inline bindings and instance methods](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2449-L2586)
and [declaration checks](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2698-L3145).

| Operation | Processing |
| --- | --- |
| Ordinary availability | Reuse `Elaboration.selected`. Concrete lists may include `lem`. Implicit, negated and `non_exec` sets exclude `lem`. Only OCaml is executable. `claimTargets` defaults lemmas and theorems to `non_exec`, assertions to all ordinary targets. |
| Rename and display | `raw` admits implicit `lem` for renaming. `displayed` retains everything for Lem, TeX and HTML. Neither test creates source bindings. A module rename capitalizes the name and rejects a second rename. |
| ASCII, messages, termination | ASCII spellings match `[A-Za-z][A-Za-z0-9_]*`. Unrestricted function and field spellings introduce aliases. Specification and class-method aliases cover all seven targets. Messages and termination settings use the latest update. An automatic setting proves no termination property. `set_flag` has no effect. |
| Term representations | `termRep_ok_iff` characterizes the exact output, including canonical subject, single target, distinct formals within the domain count, zero formals for infix and one expression per literal `%e` for special formats. Undefined entries are unavailable. |
| Inline and transform | Formals must be variable candidates. Only an unrestricted inline or transformation may be overridden. `lem_transform` includes Lem and forbids target restrictions. Unrestricted plain instance methods are implicitly inlined under their implementation identities. |
| Types, sorts and patterns | Check parameter count, bound type and length variables, and the bare backend constructor exception. A sort list may be partial and may occur once. Resolve a family and its optional eliminator, checking distinct constructor identities and the extra fallback argument for an inexhaustive family. |
| Modules | `Surface.File.imports` requests source modules. `mem_backendImports_iff` characterizes the ordered, top-level backend import requests from import, open-import and include-import. Backend names remain opaque. |

Preparation checks operands before target filtering. The duplicate-formal
and duplicate-constructor checks are conservative. Resolution, type-argument
kinds, constructor/variable disambiguation, full constructor and eliminator
types, pattern coverage, carrier interpretations, target sorts and imported
theories need further evidence. The processor records those requests and
does not assert their validity. The adapter accepts the linker's expression
fragment. An infix printer, special format, backend quotation or missing RHS
cannot supply a Core term. Nested backend expressions fail elaboration too.
Foreign operations need a separately supplied typed interpretation and proof.

## Typed expansion

[Definitions](../../../Silmaril/Logic/Lem/Directives/Inline/Defs.lean) ·
[Evaluation](../../../Silmaril/Logic/Lem/Directives/Inline/Thms.lean) ·
[Consequence](../../../Silmaril/Logic/Lem/Directives/Inline/Transfer.lean) ·
[Tests](../../../Silmaril/Logic/Lem/Directives/Inline/Tests.lean)

Lem's [`inline_exp` and `build_subst`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend_common.ml#L100-L193)
instantiate types, supply the available arguments, abstract the remaining
formals and apply any surplus arguments. The code in
`Silmaril.Logic.Lem.Directives.Inline` implements these operations for the
[total, linked Core](lem-core.md).

- `subst` takes one typed term per free variable. Under a lambda, index zero
  stays bound and every argument moves out by one index. `eval_subst`
  identifies evaluation with evaluation in the substituted environment.
- `instantiate` specializes every binder and composes type arguments at
  every global. `eval_instantiate` uses pointwise agreement of environments
  across the resulting carrier equalities. Numeric indices are already ground.
- `expand` traverses the input once. Each global becomes a locally closed
  template. Each application contracts one lambda if exposed, including
  ordinary beta redexes. A template is never recursively expanded in that
  pass. This is neither a normalizer nor a claim of syntactic identity with
  Lem's printer.

Use `expand (definitions defs) t` to eliminate one nonrecursive batch.
`eval_definitions` proves equality with evaluating `t` in `defs.extend M`
for **every** old interpretation, type assignment and environment. There is
no agreement premise. Apply this operation from newest batch to oldest.

For selected existing symbols, use a partial table `Rules F` of closed
bodies at their declared schemes. `Rules.Agrees` requires equality at
each replaced primitive for every assignment of its type parameters.
`represents_rules` derives agreement at every instance. `eval_rules` proves
equality on all open terms and `Rules.target_iff` transfers satisfaction
through any target corridor whose reduct satisfies the equations.

For replacements across fragments, supply `Templates F G n` and prove `Represents`
at the primitive instances. This compares the value of each closed replacement
with the source primitive on common type carriers for every type assignment.
`eval_expand` then handles arbitrary higher-order open expressions.
`hol_eval_iff` gives exact evaluation of the emitted sorted HOL syntax
in the induced model. Typing alone cannot discharge the agreement premise.
The tests refute it for a well-typed but incorrect interpretation of
polymorphic `const`.

## Checking refactored Lem source

[Manual §10](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/manual/refactoring.md)
describes `lem -lem input.lem`. Treat `input-processed.lem` as a proposed
source edit. Use the intended module filename for the edited bytes.
[Kernel examples](../../../Silmaril/Logic/Lem/Directives/Refactoring/Examples.lean)
show why upstream type checking and semantic agreement are separate tests.

Import [Refactoring.Thms](../../../Silmaril/Logic/Lem/Directives/Refactoring/Thms.lean).
In `Silmaril.Logic.Lem.Directives.Refactoring`, the entry point is

```lean
check .hol [("demo.lem", "let id x = x declare {lem} rename function id = keep")]
           [("demo.lem", "let keep a = a")]
```

`link` parses and links each batch starting from an empty source namespace.
Both use the first batch's Standard preparation, optionally with a certified
`profile`. `relink` takes an existing Standard link. `Relinked.parsed` stages
the two certified parses and proves that the string entry point returns
that very pair. A proposed local name correspondence uses Lem-selected
renames even when comparing the HOL4 or Isabelle/HOL source selections.
Use `b.validate history` for a manual or nonlocal correspondence.

* [Coverage](../../../Silmaril/Logic/Lem/Directives/Refactoring/Validate.lean)
  requires a nonempty set of observations. The renamed canonical value
  keys, numerical family keys and claim labels must each match the
  output in both directions with multiplicities. `Validated.published`
  accounts for every advertised identity. Both public paths must resolve
  to their intended primary. Ordinary values retain their schemes and
  source tuple grouping. Claims keep their kind.
* [Comparison](../../../Silmaril/Logic/Lem/Directives/Refactoring/Check.lean)
  can use `b.shared? keys` in dependency order through the existing
  [shared definition checker](lem-cross-target.md#checking-dependencies-by-name).
  Otherwise each side unfolds its own definition equations and projects
  the result onto the starting vocabulary. It compares typed syntax there
  after eta expansion and a beta pass. All binders and type arguments count.
  `compareAt?` normalizes each term at its own type, then uses type
  equality in the proof. This lets the kernel compare nominal argument
  vectors that agree pointwise but reduce to different functions.
* [Variant comparison](../../../Silmaril/Logic/Lem/Directives/Refactoring/Variants.lean)
  recovers a typed pair for each published constructor of an unsized
  regular variant declared on both sides. `Variants.layout?` uses
  [the installed type group](../../../Silmaril/Logic/Lem/Standard/Variant/Imports.lean)
  with its full module path and ordered members. `Relinked.constructors`
  checks the unique layout and both canonical lookups. The
  [constructor equations](../../../Silmaril/Logic/Lem/CrossTarget/Compound/Variants.lean)
  identify the curried functions by their tag and ordered fields. Anonymous
  pattern tests and selectors agree by restriction to the common starting
  world. With these pairs, `Variants.symbols?` and `Relinked.represented?`
  compare expanded terms and claim matrices in the designated runtimes.
  Unmatched symbols stay distinct.
* [Sized variants](../../../Silmaril/Logic/Lem/Directives/Refactoring/Families/Thms.lean)
  use `Relinked.matchFamily`. The two links must publish the same
  canonical constructor of the same layout without an ordinary value
  at that key. The checker rejects ambiguous tuple grouping.
  `Validated.family` proves equality of the designated interpretations
  restricted to the entire indexed signature. `Families.Agrees.profile`
  includes the ordinary and numerical arities, ranges and symbolic type.
  `.admits` and `.specialize` give a typed pair at any size assignment.
  The two datatype inclusions justify this law without sampling widths.
* [`Compared.eval`](../../../Silmaril/Logic/Lem/Directives/Refactoring/Meaning.lean)
  gives equal values for every type assignment and local environment in
  two admitted models on common carriers with equal import reducts.
  The designated runtimes meet these conditions. `Validated.scheme`
  gives equality of the published schemes. `Validated.apply` gives
  equality of whole exported functions. `Validated.holds`, `.concrete`
  and `.entails` transfer truth and refutation of the corresponding claims
  in the pinned institutions. Open matrices are checked at matching contexts
  before universal closure. Agreement alone proves neither claim true.

The certificate concerns published canonical values, all installed
numerical families and named claims. The two links can publish fresh
constructors on the same allocated carrier. Automatic family comparison
is limited to regular groups, including nested declarations and
simultaneous members with a common parameter profile. Groups with
different member profiles and numerical function definitions still
need separate proofs. The checker declines
different layouts, unavailable declarations and active foreign sites.
It does not certify all namespace aliases, type exports, effects or generated prover
text. Fresh primitive references can block projection. A failed comparison
alone is inconclusive. Inactive Lem-backend strings may remain in the
text under a prover selection. Their contents supply no equations.

### Replaying the refactoring command

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Lem.Directives.Refactoring.Tests"
python3 tests/lem/refactoring.py --out /tmp/lem-output
```

The [replay](../../../tests/lem/refactoring.py) fetches the pinned source,
builds Lem with OCaml, ocamlbuild and ocamlfind, runs `-lem`, then re-checks
each candidate with `-i` under the original filename. It also feeds the
exact strings to Lean under both prover selections. The optional output
directory holds the raw sources, separate repairs and Lean proofs.
The manual displays are completed with declarations and calls. The
module example uses capitalized identifiers as required by Lem.
The generated proofs use `import all Init.Data.String.Modify` for
kernel reduction of `String.capitalize` in renamed module paths.

| Edit | What the replay checks |
| --- | --- |
| Variant construction and matching | The unedited output replaces `wrap x` with `Box x`. `Examples.Box.validated` covers both fresh constructors and both functions at every type assignment. Another kernel replay checks an inline edit inside a pattern match. Separate [executable regressions](../../../Silmaril/Logic/Lem/Directives/Refactoring/Tests.lean) check open and closed claims and reject a swap of same-typed tags that changes a concrete assertion from true to false. |
| Sized variants | Lem inlines an identity on `packet 2 'a`. `Examples.Packet.pack` also covers the exported constructor `Pack` at every vector width including zero. Changing only the signature of `emit` to width three still links. `Examples.Packet.incompatible` refutes the correspondence by the difference in schemes. The executable regressions build a packet at width two and reject changing both function signatures to width three, dropping the family or substituting an ordinary function for it. |
| `lem_transform` | The call drops an unused argument. The [library fold](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem#L209) exchanges the list and accumulator using [the recursive equations](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L339-L344) with explicit client and alias signatures. |
| Partial application | `partial a = first a` passes. With the outer binder named `y`, Lem emits `fun y -> choose y y`. Both texts typecheck but two assertions change truth in opposite directions. `Examples.Capture.captured` refutes validation. A fresh binder restores agreement. |
| Function or module rename | The function output retains a stale Lem-only rename. Upstream rejects it although both prover selections agree. The module output refers to the new name but still defines the old module. Both linkers reject it. The edited candidates pass. A HOL-only rename leaves the Lem spelling unchanged. |
| Types | The [library `num` substitution](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem#L21-L22) and `nat` rename pass. The manual's `SET NAT NAT` requires explicit types. With `type NAT = nat` and `type SET 'a 'b = set 'a`, the kernel proves agreement of the scheme, grouping and value of `copy`. Changing the first actual argument to `bool` still links. `Examples.SetAlias.incompatible` refutes validation by a difference in the installed schemes. |

### Checking the migration library and its clients

Both the pinned compiler and the source linker reject
[`Transform.List.find`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/transform.lem#L213)
when they reach the unbound `find_non_pure`. The checked variant changes
just that occurrence to
[`findNonPure`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list_extra.lem#L133-L139).
It retains the type-only `tc` specification. The Lem printer names
a relation operation whose input differs from a set of pairs.
Neither prover selection obtains a runtime implementation for `tc`
or any of the seven bit operations.

Import [Refactoring.Imports.Aliases](../../../Silmaril/Logic/Lem/Directives/Refactoring/Imports/Aliases.lean).
`Imports.suffix hooks d fs` returns the extension from `d` and proves
that appending it gives the ordinary `Elaboration.linkAfter` result.
`Imports.equation?` takes a key and a typed expression over `d.world`.
It compares the original output definition, allowing eta, beta and
certified preferred expansions in the proposed expression.
`Equation.original` uses the preceding runtime. `Equation.same` permits
arbitrary instantiation under binders. `Equation.targets` transfers the
equation to both generated target models. No printer string participates.

[Transform.check](../../../Silmaril/Logic/Lem/Directives/Refactoring/Imports/Check.lean)
requires the exact published value keys, public resolution, both transparent
types, eight unavailable signatures and no claims or active foreign sites
in the suffix. [Meaning](../../../Silmaril/Logic/Lem/Directives/Refactoring/Imports/Transform.lean)
specifies 42 direct aliases and five typed expressions independently of the
file being checked. In particular, `Set.choose s d` discards `d`,
`Set.lfp x f` passes `f` before `x`, and
`Pmap.exist p m` ignores both parameters and returns `Map.any`.
`Pmap.bindings` passes the pair instance to `Set_extra.toList`.
`List.fold_right f xs z` means `List.foldr f z xs`.
These equations preserve the imported meanings, including their
partiality conventions. They do not identify a source map quantifier
with a native printer's quantifier. See the
[collection counterexample](lem-strings.md#migration-aliases-for-collections).

```sh
make check CHECK_TARGETS="+Silmaril.Logic.Lem.Directives.Refactoring.Imports.Tests"
python3 -B tests/lem/transform.py --focused
python3 -B tests/lem/transform.py
```

The [replay](../../../tests/lem/transform.py) checks the unchanged and
repaired root upstream with `-hol`, `-isa` and `-lem`. It runs `-lem`
on the two existing migration clients. Both parsers reject the list
client's emitted `(List.++)` on line 11. Changing it to `List.(++)`
allows re-linking. The collection client requires no edit.
The script compares the source signature lines and re-checks each
output with the original filename.

The [Lean driver](../../../tests/lem/directives/Transform.lean) uses
the mathematical profile, simultaneous word widths, guarded
`List_extra.unfoldr` with an empty list outside its domain and an
explicit empty HOL4 arbitrary list for `Set_extra.toOrderedListBy`.
It never executes import claims. The quick run selects original nodes
by line in eight dependencies, keeps nine files whole and supplies
empty namespaces for eleven unused files. The root and both clients
are complete. The full run requests all 28 dependencies unchanged
and reports the first failure. Neither run falls back to shorter inputs.
After linking, the driver checks the 47 equations, independently recovers
append and reverse-append by checking the imported recursions, then
compares all 13 client functions. Only the original client branch sees
Transform. The full-text driver executes proof-producing Lean checks.
The [small kernel tests](../../../Silmaril/Logic/Lem/Directives/Refactoring/Imports/Tests.lean)
also reject a same-typed wrong alias, a missing import and incomplete coverage.

With [the checked tuple initializer](https://github.com/hiloopai/silmaril-lean/pull/11067)
and [the shared comparison scopes](https://github.com/hiloopai/silmaril-lean/pull/11077),
the full run at [`b231163ebc`](https://github.com/hiloopai/silmaril-lean/commit/b231163ebcd7874ad98355cb381aa7b3c96adeed)
linked all 28 unchanged dependencies. The HOL4 selection produced
3,869 import jobs and Isabelle/HOL produced 3,813. Both reached the
original error on line 213. Both accepted the 61 jobs of the repaired
root and checked the client equations described above. The replay used
compiled Standard modules and the same mathematical supplies.

## Consequence

`corridor defs` eliminates defined symbols from sentences and extends
models by evaluation. `target_entails_iff` takes any model-expansive
corridor from the old fragment, for example the
[Isabelle/HOL family](lem-isabelle.md). Target consequence from the images
of the eliminated premises is equivalent to source consequence **in the
definition extensions**. It says nothing about independent interpretations
of the eliminated symbols, foreign code, or termination of recursive programs.

The [target theorems](../../../Silmaril/Logic/Lem/Directives/Inline/Targets.lean)
specialize this result to [HOL](lem-targets.md) and the
[HOL4 family](logic-hol4.md). `isabelle_equations_iff` equates inlining with
using the named definition equations in the coherent Isabelle/HOL family.
`hol4_of_proves` borrows a kernel proof with a separated library, injective
names for the retained symbols, fresh conclusion parameters and hypotheses
drawn from ground instances of the translated premises.

## Checks and corpus limits

```sh
D=Silmaril.Logic.Lem.Directives
L=$D.Linker
make check CHECK_TARGETS="+$L.Fallback.Thms +$L.Fallback.Tests"
make check CHECK_TARGETS="+$L.Output.Thms +$L.Output.Tests +$L.Carriers.Thms +$L.Carriers.Tests +$L.OrderingTokens.Thms +$L.OrderingTokens.Tests +$L.BooleanTokens.Thms +$L.Examples +$L.Tests +$L.Targets +$D.Tests +$D.Inline.Tests +$D.Inline.Targets"
python3 -B tests/lem/directives.py
```

The optional [corpus replay](../../../tests/lem/directives.py) needs Python
3.10+, Git, Make, OCaml 4.10+ with ocamlbuild, ocamlfind, Zarith and Yojson.
It fetches the pin in a temporary directory. An optional argument selects
a local Git repository containing the same commit. The
[reference adapter](../../../tests/lem/directives/reference_directives.ml)
loads dependencies and calls the unmodified type checker with an empty set
of requested backends. It supplies canonical identities and arities from
the typed AST. The [Lean driver](../../../tests/lem/directives/Corpus.lean)
compares subjects, operation kinds and destinations, then installs updates
in order within each file. At each of the 801 administrative installations
it compares all four fields of `Output.read` with the source-order state.
The defaults come from the signature scan of the original input.
It also links the unchanged
[lines 7–78 of Function.lem](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function.lem#L7-L78)
and an importing client for HOL and Isabelle using the supplied
combinator interpretations. It includes all eight definitions through
`uncurry`. The initial source imports are excluded. The client
checks partial application under a binder, four calls with no remaining
global references and higher-order uses of `uncurry`. It also wraps
the imported polymorphic `curry`. The client replacement omits three
arguments on HOL and two on Isabelle. Removing
the supplied interpretations makes the same input fail at a backend
expression.

The replay also links the complete
[Bool.lem](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem)
for HOL and Isabelle. It checks the exact five replacement keys in
order, all 22 assertion values and two client calls. The pattern
adapter handles the original match definitions. A regression rejects
a disjunction spelling for a function implementing conjunction.

The
[`List.(::)` import](../../../Silmaril/Logic/Lem/Recursion/Spine/Import.lean)
supplies the constructor at the original `val`. For both targets, the
replay checks the separate ASCII declaration in
[List.lem lines 34–36](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L34-L36)
and a client applying `List.cons`. The constructor is already installed
in this example. The [forward alias tests](../../../Silmaril/Logic/Lem/Directives/Linker/Tests.lean)
exercise the pending case, including imported spellings, collisions,
premature references and incorrectly typed definitions.

The replay checks the complete
[Debug.lem](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/debug.lem)
on both targets with the scalar adapter and a client that passes each
debugging function's output to a polymorphic inline. It checks that the
source open becomes `lem_debugTheory` on HOL and `Lem_debug` on Isabelle. A separate
declaration check uses the actual polymorphic `const` from
[`library/function.lem`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function.lem#L27-L31)
under a same-typed binder for Isabelle and refuses the HOL override as source.

Of 75 files, 73 parse, with 7,290 declarations including nested modules.
The reference checker accepts 58 of them.

| Reference lookup data | Explicit directives | Updates including implicit effects | Target installations |
| --- | ---: | ---: | ---: |
| Unchanged inputs | 2,203 | 3,131 | 7,814 |
| Supplementary lookups for four rejected inputs | 7 | 63 | 401 |

The second row uses separate OCaml probes while Lean reads the unchanged
files. `library/transform.lem` needs the spelling `findNonPure` in place of
`find_non_pure`. The warning test uses a prefix. Two class tests use
prefixes with a numeric annotation or explicit bit literals. The remaining
eleven type errors have no directive effects. The two rows count directive processing. They do not
establish whole-corpus typing, correctness of resolution, or semantic
agreement of all 1,337 term and 708 type representations. See the
[surface comparison](lem-surface.md) for the two syntax errors.
