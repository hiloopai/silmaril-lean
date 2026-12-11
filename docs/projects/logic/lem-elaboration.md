# Linking Lem source files

[Elaboration.Defs][api] links a closed collection of named Lem files for one
target. [Elaboration.Thms][laws] connects their original declarations to
typed terms, a model of their definitions, and the [Lem institution](lem-core.md).
A claim that computes to false is a valid linker output.

```lean
module
import Silmaril.Logic.Lem.Elaboration.Examples.Thms
meta import Silmaril.Logic.Lem.Elaboration.Examples.Defs

open Silmaril.Logic.Lem Elaboration

local instance : Core.TypeModel := Core.TypeModel.unit

#eval (linkSources .hol Examples.sources).map fun d =>
  d.development.claims.map fun c => (c.key, c.value)

#check Examples.verified
```

The input is in reverse dependency order. File `a.lem` defines `let id y = y`
and then `let x = id true`. Both signatures are inferred.
File `b.lem` contains the following declarations.

```lem
import A
assert p : A.x
assert q : let y = A.x in y
```

[Examples.verified][example] has no hypotheses. It proves that `linkSources`
succeeds and that the claims retrieved by the two full keys are assertions.
The first computes to true. The second term is a local binding of the first
with body variable zero. [Core.Examples.letProof][beta] supplies an internal
HOL certificate for the sequent with premise `p` and conclusion `q`. Hence
`q` follows from `p` in all interpretations, and both are true in the
definition model for **every** interpretation of type families. The
[proof][example-proof] reduces the parser by `cbv` and checks the subsequent
link, lookups and term equalities in the kernel.

## Interfaces and guarantees

- `linkSources target sources` takes a list of filename/text pairs. Its
  `SourceDevelopment` contains the parsed inputs, a proof of the parse result
  and a `Development`. `linkFiles` starts with ASTs and makes no claim about
  how their text was parsed. Both return `Except Surface.Diagnostic`.
- A [TypedFile][file] records its fresh name, satisfied dependencies, final
  scope, ordered expression obligations, a scope derivation and typed code
  over the preceding files. The development stores the file chain, public
  interfaces, final `World` and a permutation of the inputs. `ordered` proves
  topological ordering and freshness using only source filenames and imports.
- `Development.exported path type` checks a qualified public name at a
  closed core type. Evaluate `r.term.value b.world.model Fin.elim0` on success
  with result `r` to obtain a Lean value, including a function. `b.claim? key` retrieves
  a claim by its lexical file and module path followed by its label.
- [Specifies][sig], [Lowers][expr] and [Layout][layout] describe source
  types, resolution, expressions and declaration effects independently of
  checker success and fuel. `Lowers.hasType` derives core typing on erased
  syntax. `Checked.check_erase` gives exact core checker recovery.
- Given lexical occurrence `InSources`, `Development.specified` discharges
  any `val`, including in a child module. `defined` needs a selected plain
  binding. [Defines][code] gives agreement with the specification, a body
  lowering before the key exists, its transported lowering, final lookup
  and equality with the body's meaning at every type model and assignment.
  `Extension.reduct` and `lookup` preserve earlier meanings and symbols.
  `key_injective` rules out two canonical keys denoting the same typed symbol.
- `claimed` takes an active claim occurrence. `obligation_origin` proves the
  converse for a member of `obligations`. `obligations_eq` preserves the precise
  sequence of claim obligations, including scope. `claims_eq` identifies
  the concrete subset observed by `claim?`. `Claim.lowers` and
  `value_origin` justify the final erasure and its value in the original scope.
- `Certificate.entails` requires an internal `HOL.Proves` derivation for
  the translated claim terms. `Certificate.sound` additionally requires all
  premises to evaluate to true in the selected definition model. The kind
  and label of an assertion, lemma or theorem supply no proof. These results
  do not verify external prover output or the upstream compiler.

## Files and scope

The reference is [Lem at 3802cb0][lem], particularly the [dependency
resolver][deps], [compiler driver][driver], [resolved imports][imports],
[typechecker][checker] and [context updates][context]. See the
[surface guide](lem-surface.md) for the manual, grammar and parser tests.

1. Use a simple ASCII basename with the `.lem` extension and capitalize
   its first letter. Directories confer no identity. Schedule on the
   capitalized roots of top-level source imports. Missing files, duplicate
   module names and cycles are errors. If the first file is blocked, move
   its least missing dependency to the front. The [scheduling proofs](lem-coverage.md#scheduling-and-reordering-files)
   give progress and the conditions for reordering a batch.
2. As in the pinned driver, filter previously compiled files by **full**
   import paths and the resolved transitive requirements of file modules.
   `mem_startScope_iff` characterizes this filter. Thus `import A.N`
   requests file `A` for scheduling but cannot alone put `A` in scope.
   Use `import A` followed by `open A.N`, or make `A` visible via another
   import. Nested import actions do not request additional files.
3. Resolve every path of a grouped action in the same incoming environment.
   Plain import checks the modules. Open adds their exports to local scope.
   Include also re-exports them. Later names win. A nested module inherits
   visible names and exports only what it publishes. An alias keeps the
   original module identity, including for transitive import computation.
4. Keep canonical names as lists of components. A dot inside one escaped
   name cannot impersonate a module boundary. Locals shadow globals, and
   a value prefix commits a dotted name to field selection. A pending
   specification or an inactive binding can shadow an imported name.
   A reference without a preceding active definition fails.

## Signatures without a target implementation

Compose [`Unavailable.adapter t D`][absent] and `Unavailable.rules t`
before adapters for directives. The [five defaults in Basic_classes][defaults]
have a `val` and an explicit empty function representation for HOL and Isabelle.
Upstream [locks that slot][lock] and [errors on emitted references][emit].
The linker can check such a signature and export it for checking inactive
fields. It allocates no Core constant, numeric family or body.

```lem
val (++) [`add`] : forall 'a. 'a -> 'a -> bool
declare ascii_rep function add = `alsoAdd`
declare hol target_rep function alsoAdd =
;;
```

The planner scans each lexical block for preceding local specifications
and selected empty directives, following unrestricted ASCII spellings.
This scan only suggests which obligations to open. Nothing enters scope
before its `val`. The common source rules check the signature in the
preceding type namespace and preserve the primary and ASCII names.
`Scope.pendingUndefined` requires the later directive to resolve in the
same block, have distinct formals within the arrow arity, and consume the
obligation once. A different target can have an ordinary definition.
An inactive definition at the local alias leaves the binding intact.

After resolving a visible spelling, use `ns.unavailableAt key` for the
frozen signature, or pass `ns.unavailable` to an inactive type checker.
An unrestricted ASCII directive can re-export the key or repeat the same
local alias. It cannot retarget a reserved spelling. The original val and
subsequent directives remain in the declaration history. The separate
`Publication.unavailableAliases` channel preserves the ordinary
`Build.pendingAlias` guarantee of a runtime symbol or family.
Given separation, `Build.pendingAlias_available` rules out a type-only
entry at an ordinary forward alias's canonical key.

For a known target omission with no explicit empty directive, a separate
policy can justify `Unavailable.specPub x ascii sig`. The common rule still
checks the exact source val, both spellings and type formation. An arbitrary
missing definition remains an error. Empty representations of imported
or already implemented values, fields, constrained signatures and open
numeric families are outside this adapter. An [overridable default
inline in Num][overridden] needs its own directive rule and a checked
replacement. An explicit empty directive cannot supply that replacement.

The [public laws][absent-laws] apply to arbitrary policy compositions.
`Unavailable.sites_module` gives the scope equation for a nested block.
Its declarations start with fresh local spellings and the parent resumes
with its own spellings. A [two-file kernel test][absent-kernel] reduces
the parser with `cbv`, then checks linking, the imported alias, its scheme
and the absence of a runtime implementation with `decide +kernel`.

- `Build.unavailable_iff` characterizes the complete registry for a build
  starting with empty imports. Membership at an exact key and signature
  is equivalent to `Unavailable.Issued` in the linked jobs. Its witnesses
  are checked plain or class-qualified source specifications. The latter
  retain the constraints and check the underlying type. Class validation
  is the installing policy's responsibility.
- `Build.unavailableBefore` takes a split of the linked jobs at an
  installation and a successful type-only lookup in its frozen namespace.
  The issuing job lies in the strict prefix. `Build.unavailableAliasBefore`
  derives that lookup from the alias publication. Both laws start from
  empty imports and apply to a complete development built with `linkAfter`.
- `Build.publicUnavailable` starts from a successful type-only lookup at
  the public root or in a nested module. With empty initial imports,
  separation and an extension into the final world, it recovers the
  issuing job and excludes both runtime lookup channels in the earlier world.
- `Build.unavailableSpec` and `Build.unavailableAlias` take an installation
  job and its advertised entry. They recover the source form and typed
  registry entry. `Build.install_origin` supplies lexical occurrence.
- `Build.confirmedUndefined` requires the job to await a representation.
  `Build.undefinedSource` works in reverse from a selected empty function
  directive in the inputs to a preceding checked val at the resolved key.
- Successful `linkSourcesWith` and `linkAfter` imply `Build.separated`.
  Given this check, registry membership and any extension into the final
  world, `Build.noImplementation` rules out ordinary and numeric lookup in
  that earlier world. Use the identity extension for the final world.
  The check covers hidden private symbols and every file in the registry.
  It places no semantic restrictions on an arbitrary user-supplied rule
  for unrelated syntax.

The [regressions][absent-tests] cover shadowing, forged signatures and a
private implementation injected by a later file. The [library replay][absent-run]
uses all of Bool, the five defaults, the original inactive SetType field
and the unoverridden Num inline. It checks the field with and without the
type-only lookup. It does not require an interpretation of polymorphic
equality or claim that either library closure is fully executable.

```sh
# LEM is a checkout of rems-project/lem
test "$(git -C "$LEM" rev-parse HEAD)" = 3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
git -C "$LEM" diff --exit-code HEAD -- library/bool.lem library/basic_classes.lem library/num.lem
lake build --wfail +Silmaril.Logic.Lem.Elaboration.Thms +Silmaril.Logic.Lem.Elaboration.Unavailable.Tests +Silmaril.Logic.Lem.Standard.Defs
lake build --wfail +Silmaril.Logic.Lem.Elaboration.Unavailable.Kernel +Silmaril.Logic.Lem.Elaboration.Adapter.Tests
lake env lean -DwarningAsError=true --run tests/lem/Unavailable.lean "$LEM/library"
```

[absent]: ../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Defs.lean
[absent-laws]: ../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Thms.lean
[absent-kernel]: ../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Kernel.lean
[absent-tests]: ../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Tests.lean
[absent-run]: ../../../tests/lem/Unavailable.lean
[source-alias]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3067-L3093
[defaults]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L160-L196
[lock]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2722-L2723
[emit]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend_common.ml#L493-L498
[overridden]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/num.lem#L276-L278

### An adjacent declaration for another target

The [Standard policy](../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Inactive.lean)
extends the empty-directive adapter. For example, both HOL4 and Isabelle
keep the type and both spellings of this function. Neither backend can
call it.

```lem
val f [`identity`] : bool -> bool
let {coq} f x = x
```

The next sibling of an ordinary `val` must name its local primary.
`Inactive.Origin` distinguishes two cases.

- A plain `let` is selected for at least one other target and excluded
  from this one.
- A function `target_rep` for a different target has no formals and a
  single backquoted identifier. The checker requires a nonempty name
  satisfying `Directives.simpleAscii`. No foreign code is run or validated.

A later selected binding or local function representation at either
spelling takes precedence. For a printer, the scan also checks for a
conflict on the printer's own target. The policy defers on a fresh
local ASCII spelling that could name another implementation. Nested
modules have separate scopes. Empty directives retain their confirmation
check. Only an adjacent candidate needs a scan of the remaining siblings.

The pinned checker [starts a val with no targets][val-targets],
[adds targets for definitions][body-targets] and [rejects uses on
unimplemented targets][use-targets]. It checks the inactive body and
allows an unused bare `val`. Standard checks the signature and the
inactive binding's name and selection. It makes no typing claim about
the inactive RHS. An ordinary unused `val` without a source justification
remains an error.

[`Linked.inactiveSpec`](../../../Silmaril/Logic/Lem/Standard/Thms.lean)
takes a job publishing `Unavailable.specPub x ascii sig` without awaiting
an empty directive. It excludes top-level library modules and
`BitwiseCompatibility`, which have dedicated omission rules. Given
separation and an extension from any earlier world into the final one, it
recovers the typed signature, original file, lexical block and exact
suffix beginning with the `val` and its inactive sibling. Both runtime
lookups fail in that earlier world. Successful source links and
continuations imply separation. `Origin.plain_inactive` rules out a
selected plain binding of either spelling anywhere in that suffix.

The [three-file kernel fixture](../../../tests/lem/examples/Inactive.lean)
uses the [Cmm tree and measure declarations][cmm-tree] with a Boolean
execution type, the [Classes3 Coq printer][inst-coq] and an importing
client. For both selections it checks dependency order, aliases,
signatures and absence of implementations. The optional replay checks
both exact slices and compares rejection of selected uses through all
four names. The reference run uses Pervasives and the complete Classes3
source. The Lean fixture links neither complete original file.

```sh
lake build --wfail +Silmaril.Logic.Lem.Standard.Thms +Silmaril.Logic.Lem.Standard.Tests +Silmaril.Logic.Lem.Shallow.Batch +Silmaril.Logic.Lem.Shallow.Replay
lake env lean -DautoImplicit=false -DwarningAsError=true tests/lem/examples/Inactive.lean
# With a built checkout of the pin above
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/lem/examples/Inactive.lean "$LEM"
```

[val-targets]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2301-L2317
[body-targets]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2008-L2016
[use-targets]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1213-L1225
[inst-coq]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/classes3.lem#L13-L14
[cmm-tree]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/cpp/cmm.lem#L282-L292

### Opting in to a signature block

[MachineDefTypes][ppc-comparison] declares `compare_instruction_instance`
but its proposed implementation is in a comment. Lem accepts the
declaration and rejects a use on either target. To retain the type only,
append [`Unavailable.Signatures.adapter t path D`][signature-block] to
the existing policy with `Adapter.combine`. Select the **lexical** path
(here `["MachineDefTypes"]`). Standard and its inactive-body rule above
are unchanged.

The fallback accepts module actions, type groups and unaliased
specifications only. All module actions must precede the requested
specification. Its value name must occur once among the specifications,
be fresh in both namespaces and avoid every constructor or field of the
local type groups. The ordinary checker must also validate the scheme.
This is intentionally narrower than the pin, which allows some unused
specifications beside definitions, after shadowing, before imports and
with ASCII aliases.

[`Signatures.absent`][signature-laws] needs an `issued` job in a
separated build, even when policies are combined. It recovers the
actual source file, lexical block, declaration position and checked
type. The canonical key is in the unavailable registry and vacant in
both runtime tables of the final world and every world it extends.
`Origin.noProducer` excludes value bodies and backend directives
throughout the block.

The [kernel fixture][signature-test] links two strings and proves that
both the included module and its alias resolve to the original absent
key. The [differential replay][signature-replay] checks rejection through
both names and compares 16 cases per target. It also checks the original
MachineDefTypes, MachineDefFreshIds, BitwiseCompatibility and 28 libraries
with **slices** of MachineDefUtils and MachineDefValue. The verifier
checks the exact comparison signature and rejects a subsequent use.
This larger acceptance check is executed and is outside the counts for
whole example closures.

```sh
python3 -B tests/lem/signatures.py --native
```

Omit `--native` to use the interpreter. Pass a local Lem Git repository
as the last argument to fetch the pin without a network connection.

[ppc-comparison]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/examples/ppcmem-model/machineDefTypes.lem#L372-L376
[signature-block]: ../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Signatures/Defs.lean
[signature-laws]: ../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Signatures/Thms.lean
[signature-test]: ../../../tests/lem/examples/Signatures.lean
[signature-replay]: ../../../tests/lem/signatures.py

#### Whole reconstruction of a signature block

Import
[`Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Whole`](../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Signatures/Whole.lean).
Under the [default PPC policy](../../../tests/lem/examples/Recovery.lean)
keep `PPC.incl` and the hooks of `PPC.full`. Extend the existing
`Reconstruction.Whole.Bundle` at the path selected by the adapter.

```lean
let common := common.union (Bundle.ofInstall (Unavailable.Signatures.Whole.install ["MachineDefTypes"]))
```

The callback checks the original unaliased signature in the preceding
scope, the full publication, block eligibility, both runtime tables and
the identity extension. `Whole.preserves` derives the declaration rule
of `Signatures.rules` for the issued frames and preservation of every
interpretation by reduct. It introduces no primitive. `Whole.Header.absent`
applies the source and absence theorem above when the job occurs in a
separated build. Neither proof requires every job of a mixed policy to
come from the signature adapter.

The comparison takes two `MachineDefTypes.instruction_instance` arguments
and returns `Basic_classes.ordering`. Its comment contributes no expression
operand. On the intact Isabelle import the signature can be retained and
a use must fail. The default HOL4 link stops in
[`MachineDefValue`](lem-words.md#ppc-bitwise-compatibility) before reaching
this declaration. The callback changes neither admission nor recovery.

```sh
lake build --wfail +Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Tests
```

## Lowering coverage

This table covers [source AST families][syntax] in the generic checker.
Concrete policies can add forms in the last column. The parser's production
coverage does not measure semantic coverage.

| Form | Supported | Diagnosed or deferred |
| --- | --- | --- |
| Types and schemes | `bool`, `nat`, `list a`, products of two or more components, arrows, parentheses, rank-one parameters and scoped nominal or transparent profiles with interleaved types and closed sizes | Wildcards, backend types, free lengths, class and range constraints |
| Signatures and instances | Rigid `val`, type-only specifications with the adapter above, implicit annotation parameters, optional ASCII alias, checked instances, principal inference for the implicit fragment, optional checked schemes for unsigned adapter forms | Missing definition, duplicate, late or inconsistent specification, ambiguous instances, polymorphic local bindings |
| Bindings and patterns | Plain nonrecursive values and curried functions, bare or singly parenthesized variables, typed variables, function result annotations | Wildcards, destructuring, constructor, literal, alias and offset patterns, inline and transformation bindings, recursive groups |
| Expressions | Resolved identifiers, Boolean literals, grouping, blocks, annotations, application, infix, lambda, local let, conditional, tuples, list literals | Unit, character, string, bit and numeric literals, length variables, vectors and slices, records and fields, cases, quantifiers, sets, comprehensions, monadic and backend expressions |
| Declarations | Modules, aliases, all five source module actions, specifications, plain definitions, Boolean assertions, lemmas and theorems with [polymorphic closure](lem-shallow.md#polymorphic-claims) | Type groups, inductive relations, classes and instances, active backend directives and imports, free term variables and unresolved type constraints |
| Targets | One of HOL, Isabelle, Coq or OCaml, explicit sets, complements and `non_exec` | Document output, simultaneous validation for several backends |

[Resolution][implicit] fixes local indices and canonical global identities.
In the annotation-free fragment, [rank-one inference](lem-inference.md)
supplies missing lambda domains and fresh type arguments at every global
use. It solves application, conditional, tuple, list and local-binding
constraints together. At an unsigned declaration boundary, principal
inference generalizes in order of first occurrence in the result type.
A phantom parameter or hidden variable absent from that type makes
implicit instantiation ambiguous.
Local bindings remain monomorphic. Signed bodies and claims check at a
rigid type. Fully determined atoms keep their explicit instances.

[Resolved.lowers][infer-laws] proves that any well-typed reconstruction with
the same erased, resolved tree lowers the source. `Principal.instance_iff`
characterizes all result types in any parameter scope for that tree, and
`Principal` also requires uniqueness at each type. `Admitted` accepts
agreement with a supplied signature, monomorphic synthesis, principal
generalization, rigid annotation parameters or a rechecked proposal.
The separate [quantified projection rule](lem-sugar.md#a-type-parameter-absent-from-the-boolean-result)
preserves a parameter bound in the body but absent from the result type.
A [bare scheme alias](lem-sugar.md#forwarding-a-scheme-through-a-bare-name)
can transfer such a parameter by the identity substitution at the
registered scheme. A [direct application to a ground argument](lem-patterns.md#polymorphic-pattern-exports)
can retain each undetermined parameter of a global with phantom slots.
`Forwards.instances` classifies the full vector of type arguments for
the checked domain. These rules do not promise unique reconstruction
after type erasure. Principality concerns the fixed identities and binder
structure. It does not assert uniqueness among interpretations of
overloaded syntax.

The [specialization theorems][instances] take a `Principal` witness and
a resolution of the same source in the same world and scope.
`Principal.check_instance` recovers the instantiated body at **every**
substitution, and `Principal.instance_value` equates any such
reconstruction with the polymorphic value at the substituted carriers.
For a resolved class view, `Principal.qualified_check` reduces checking
at a chosen constraint prefix to dictionary insertion into that
specialized body. Both operations may fail. `Principal.qualified_iff`
additionally needs the backend to decide search at that specialization.
It characterizes success by validity and the ordered translation relation.
It gives no minimality or uniqueness guarantee for the constraint prefix.

Annotations, reserved names and specialized forms interrupt joint inference.
The bidirectional checker retains annotations, checks complete instances
by substitution into the entire scheme and can infer smaller subtrees.
It can constrain a polymorphic head with a checked argument. A typed
function result binds inside its parameters. A mixed body may still need
an explicit signature, including when unannotated parameters surround
a specialized form. It is never generalized by discarding annotations.

For an unsigned binding such as [`genericCompare`][generic],
[`annotationParams`][annotations] collects the distinct ordinary type
variables in the lowered binding's **source syntax**. Names are ordered
by first occurrence in the traversal and shared across parameters,
local lets, annotations and adapter children. Each definition starts
a fresh scope. The checker passes these rigid names to the composed
expression checker. A preceding `val` supplies its own parameter scope
instead. For the separate claim rules see [polymorphic claims](lem-shallow.md#polymorphic-claims). The pinned checker
[checks free variables at the binding boundary][free].

`Annotated` requires the exact list of names, no duplicates and an
occurrence of every slot in the exported Core type. `Code.defn` also
requires lowering at that signature. [`Annotated.unique_args`][laws]
proves that two substitutions yielding the same type agree on every
slot. This rule rejects hidden annotation variables. It does not
generalize additional unknowns or establish principality for mixed forms.

#### Joint inference with written types

For `let k (x : 'a) y = x` the first domain and the result share a
rigid parameter. The second domain is independent. When ordinary
synthesis and eligible adapter proposals do not supply a type,
[`Annotation.inferFormals`](../../../Silmaril/Logic/Lem/Elaboration/Code/Formals.lean)
uses the registered signatures to solve for the simple domains, any
outer result annotation and the ordinary body together. It rejects
hidden instance variables. The [checker][body-check] then lowers the
original definition with the active hooks at the complete signature.
A preceding `val` bypasses this fallback.

A definition without formals can use the same fallback when its outer
result has a hole, as in `let empty = ([] : list _)`.
`InferredFormals` requires all annotations to form in the original
rigid scope, all parameters to occur, and either unique grouping or
a grouping witness from this source. [`Annotation.formal_instances`][laws]
characterizes the instances of the generalized type for any successful
unification and fixed substitution on the written slots.
`InferredFormals.unique_args` recovers the entire substitution from
an instance. Neither result asserts principality for arbitrary source
hooks. The [two-file example](../../../Silmaril/Logic/Lem/Elaboration/Examples/Formals.lean)
proves the exported function equation for arbitrary pointed carriers and
checks both a true assertion and a false theorem.

For `let apply (g : 'a -> _) x = let y = (x : 'a) in g y`,
the input of `g` and the inner annotation share a named type. Its
result becomes a fresh parameter. The example above also proves
`apply g x = g x` at arbitrary input and output carriers.

For `let f x = ((x,x) : _ * _)`, the two holes are independent
until the repeated use of `x` forces them to agree.
`Duplicate.f_eq` in the same example proves `f x = (x, x)` for
every pointed carrier. With `let f x y = ((x : _), (y : _))`
the two inputs can have different types.

- [Inner ascriptions](../../../Silmaril/Logic/Lem/Elaboration/Resolve/Proposal.lean)
  use a private function slot of type `a → a` to constrain both the
  child and its result. For complete types, `Annotation.slot_context`
  identifies the rigid type. With holes, `innerConstraints` allocates
  variables for each occurrence before generating body constraints.
  Distinct physical byte offsets select these slots. `inner_context`
  identifies their patterns and `slot_push` tracks them under a binder.
  `ascribed_iff` characterizes the typed reconstructions of the
  application. The slots exist only in the inference problem.
  After a successful allocation, [`inner_block`][laws] preserves
  the byte offsets in input order. Two assignments produce the same
  list of types exactly when they agree throughout the allocated
  interval. `inner_independent` combines any two assignments at any
  cut in the list of annotations. This independence holds before
  imposing equations from the body, which can equate different holes.
- [Partial annotations](../../../Silmaril/Logic/Lem/Elaboration/Signature/Partial.lean)
  resolve written names even with a differently ordered `val`.
  Each `_` gets its own index. The outer result and each formal
  reserve fresh blocks after the body variables.
  `PartialDomain.Template.instances` identifies the solutions with
  unique name-preserving instances. `holes_eq` proves that two
  assignments give the same type exactly when they agree on that block.
- [Ordinary source typing](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Thms.lean)
  retains the original annotation. `Typed.ascription_iff` requires
  `Annotation.Fits` and a typed child at the same carrier.
  `Annotation.fits_complete` recovers the original `TypeIn` rule
  when numbering introduces no holes. The
  term reader rechecks the supplied child. The [shape reader](../../../Silmaril/Logic/Lem/Reconstruction/Shape/Thms.lean)
  also checks its tuple boundaries. `Ascription.unique` proves that
  the full or partial annotation determines at most one grouping
  at a given carrier.

This follows the pin's [fresh wildcards and pattern annotations][wild]
and [equations for typed expressions][typed].

#### Tuple boundaries and symbolic lengths in partial annotations

`let f x y = ((x,y,x) : _ * _ * _)` returns a flat triple.
`bool * _ * bool` and `bool * (_ * bool)` can yield the same Core
carrier, but they require different source keys. `PartialDomain.AtKey`
pairs a checked instance with the boundaries of the original type.
[`Boundaries.tuple_iff` and `Grouping.typed_iff`](../../../Silmaril/Logic/Lem/Elaboration/Shape/Thms.lean)
require one key per written component and agreement from the child
when grouping is ambiguous. The checker follows parentheses, arrows,
lists and products. [Typed patterns](../../../Silmaril/Logic/Lem/Pattern/Linker/Thms.lean)
can use a known input type and check against its key. Unsigned
ordinary functions with partially annotated tuple parameters record
the key of the entire arrow for subsequent imports.

The same joint inference pass can unpack an unsigned parameter such as
`let middle ((x,y,z) : _ * _ * _) = y`. Each binder or ignored component
gets a separate input slot. An annotation on the containing pattern
constrains its entire product. On a successful pass,
[`Annotation.formal_block`](../../../Silmaril/Logic/Lem/Elaboration/Thms.lean)
proves that two assignments yield the same domains exactly when they
agree on all slots allocated in that pass. This is before imposing
the annotation and body constraints. The original pattern and body
must still check at the resulting scheme and key. The
[projection example](../../../Silmaril/Logic/Lem/Elaboration/Examples/Projection.lean)
proves the middle-component equation at three arbitrary carriers in both
induced models. The proposal reads variables, wildcards, tuples,
parentheses and ascriptions. Other patterns need other proposals
or an expected domain.

For `(x : vector _ ''n)`, the [symbolic checker](../../../Silmaril/Logic/Lem/Numeric/Source/Partial.lean)
numbers only ordinary holes. It forms the template in the original
length scope, recovers the ordinary arguments from the operand or
pattern domain and fixes written names by lookup. It compares the
entire substituted type with the observed type **before** choosing
widths. [`Partial.Instance.erase`](../../../Silmaril/Logic/Lem/Numeric/Source/Thms.lean)
proves agreement at every assignment, including zero.
`ascribed_complete` recovers complete formation when numbering adds no slots.

The [checked examples](../../../Silmaril/Logic/Lem/Elaboration/Examples/Structured.lean)
read both tuple keys and their original denotations, prove the
polymorphic triple equation, and identify the vector identity at all
widths. `Vectors.original` gives the whole-file source law with pinned
imports on the HOL4 and Isabelle/HOL selections. The examples also
transport both equations to the induced prover models. The pinned compiler
typechecks the vector example for both, but its HOL4 transformation fails.

A hole cannot choose an ambiguous grouping by itself. The ordinary
boundary reader can still decline partial applications of named types
with ambiguous arguments. An alias must preserve all template parameters.
The symbolic check requires exact size expressions and a determined type.
It does not infer missing lengths. Inference inside arbitrary adapter forms
and local lambda applications remains incomplete. A `val` still needs a
complete scheme.

[wild]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1013-L1045
[typed]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1331-L1341

#### Adapter proposals

An expression adapter can supply [`Hooks.propose w hr hd ns rhs`][hooks]
for forms such as the unsigned constructor matches in
[`maybeCompare`][maybe-compare] and [`either_setElemCompare`][either-compare].
For an unsigned definition without annotations, the linker tries proposals
when resolution declines. The hook sees the preceding world and frozen
namespace. `none` lets the next hook try.

The first `some scheme` commits to [`checkProposal`][body-check]. It
allocates distinct rigid names, checks that every slot occurs in the
result type and runs `checkBodyWith` on the original source using all
composed expression hooks. Failure ends the job. Success certifies
scheme equality and [`Proposed`][code], including the original lowering.
[`Proposed.unique_args`][laws] gives uniqueness of the parameter
substitution for a given instance. There is no promise of principality
or completeness. The [adapter tests][adapters] instantiate a Boolean
match at two types across imports and reject a bad branch, an unbound name
and a scheme with an unused slot.

An unsigned do block or quantifier with annotations takes a separate
route. So does a function annotated only in its formal patterns when
at least one formal lacks a whole-pattern ascription, as in [the nested pair in `exps`](lem-patterns.md#partially-typed-tuples).
If ordinary monomorphic synthesis fails, `groundBinding?` checks
every annotation in the declaring namespace with empty type and length
contexts. Only then can an adapter propose a scheme. Its grouping must
be unique, every parameter must occur and the original body must check
at that scheme. `Proposed.annotations` records the two alternatives.
For a nonempty annotation list, [`Proposed.ground_binding`][laws]
recovers the form of the body, the independent type formation of every
annotation and the grouping condition. The [sugar adapter](lem-sugar.md)
uses this route for unsigned monadic functions and nested restrictions.
Whole-body ascriptions and open annotations retain their usual rules.

If all proposals for an annotation-free body decline, [`registeredDefinition`][body-check] tries
the registered schemes of reserved occurrences, including imported
inline definitions. `Resolved.of_signatures` preserves lexical binding
and every canonical symbol. A polymorphic solution supplies only the
type for rechecking the **original** RHS with the active hooks. The
result carries a principal witness for the resolved tree and separate
`Proposed` evidence for the executable, which may expand an inline.
It does not identify these two terms. A failed recheck ends the job.
Without a polymorphic solution the checker falls back to monomorphic
synthesis. Within a local let, `localHint` can use constraints from the
continuation and the expected result to check the RHS at one fixed type,
consistent with the [pinned scope rule][local-scope].

The [type grammar][tuple-grammar] groups prefix application before
products and products before right-associative arrows. For example,
`list 'a * bool * 'b -> 'b` takes a triple as its single argument.
[`TypeIn.tuple_iff` and `Resolved.tuple_iff`][infer-laws] identify
the same Core type and resolved expression as a right fold of pairs,
for any tuple of at least two components. The original tuple remains
in the lowering derivation. Only actual components reach expression
hooks or reservation checks.

[Upstream compares tuple arities][tuple-arity]. The ordinary checker
retains the source type of a pending `val` and checks visible tuple
literals against it and local type annotations. It catches direct arity
clashes, including within a list, a grouped component or a function
result. A flat triple and a pair ending in a pair have the same Core
carrier. The fold theorems concern representation only.

#### Grouping across files and callbacks

The [annotation reader](../../../Silmaril/Logic/Lem/Elaboration/Shape/Annotation.lean)
records the grouping of an ordinary signed declaration at its `val`.
For an unsigned declaration, an ascription of the entire RHS can
supply a key in the incoming scope. Parentheses and blocks preserve
this evidence. An annotation on an argument or inside a lambda
cannot stand for the type of the entire definition.
`Namespace.schemeKey` looks up that key by canonical name and exact
scheme, including through module and ASCII aliases. The key contains
proofs of validity and equality of its lowering with the Core carrier.
For example, `bool * bool * bool` has three immediate components,
whereas `bool * (bool * bool)` has two. No tag enters the runtime type.

The layout pass runs before type inference. When an ordinary unsigned
job has an ambiguous scheme, the checker requires a grouped key for
the entire original RHS in its declaring namespace. `World.inferred`
keeps that key under the canonical name across ordinary definitions,
primitive installations and later files. `Shape.sourceScheme` reads
it at the exact scheme. See [inferred exports and reexports](lem-patterns.md#inferred-exports-and-reexports)
for the origin and scope theorems and an imported counterexample.

This distinction survives a resolved nominal head such as
[`maybe (nat * nat * nat)`](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/do_notation.lem#L44-L53).
The checker keeps the declared argument order, specializes fixed lengths
and substitutes grouped type arguments into the frozen template. An
abbreviation can repeat or reorder these arguments. The datatype
adapter saves a [symbolic key](lem-datatypes.md#tuple-grouping-through-type-abbreviations)
when the template itself has ambiguous grouping. A provider that
supplies only the erased type in this case cannot use this rule. The expression
under an ascription still needs to check at the requested grouping.

The [expression reader](../../../Silmaril/Logic/Lem/Elaboration/Shape/Expression.lean)
is optional. In `Hooks.expressionKeys w hr hd ns ps go ls Γ δ e hint`,
given a `Checked` term `c`, use `c.shape (Shape.read fuel) δ`. The
result includes evidence about grouping at the original node. A binder
inherits its key from the parameter annotation or the signed domain.
A local binding uses its checked right-hand side. An unchanged suffix
of the local names retains keys at matching carriers through `go`.
A new binder shadows the old one even when both have the same carrier.

Use `Hooks.expressionGroup w hr hd ns ps go ls Γ δ e hint group`
to extend `δ` or forward a grouped result into children. Declaration
hooks may use `Hooks.installKeys w hr hd s d p go` and call
`go ps ls Γ δ rhs (some carrier) (some key.val)` on the original
right-hand side. The recursive checker validates the key and its
lowering to the synthesized carrier. The same lowering and installation
premises apply to both kinds of hook.

The ordinary checker compares known keys across parameters, arguments,
branches, result annotations and tuple or list components. When an
unsigned resolved tree contains a scheme with ambiguous products, the
checker rechecks the body at the inferred scheme before admitting the
principal Core witness. Adapter rules still need their own justification.
The [source laws](../../../Silmaril/Logic/Lem/Elaboration/Shape/Thms.lean)
give the following guarantees.

- `Shape.TypeOf.lowers` derives `TypeIn` for the lowered key from any
  annotation derivation. `Action.promised_shape` identifies the source
  type and checking namespace of an ordinary specification with a key.
  `Action.ascribed_shape` recovers the preceding scope and written
  ascription from an unsigned job and its exported slot.
- For a table application with a visible binding and ambiguous key,
  `TypeOf.binding_iff` recovers the checked profile, original slot
  derivations and equality of their lowerings to the ordinary arguments.
- For a key whose grouping cannot be read from the carrier alone,
  `TypeOf.tuple_iff` and `Grouping.tuple_iff` require evidence at every
  original position. `Grouping.local_iff` and `Grouping.global_iff`
  distinguish a bound spelling from a resolved canonical reference.
  `Of.global_instance` relates the key substitution to the complete
  Core type instance for an unshadowed path at an ambiguous carrier.
  These three name laws require a terminal identifier. For paths
  that split into field selections, use
  [`Projects.grouping_iff`](lem-datatypes.md#tuple-grouping-in-constructors-projections-and-updates).
- `Grouping.typed_iff` requires the same ambiguous key for the original
  expression and its annotation. `Grouping.list_iff` requires all
  elements of a nonempty list at the same ambiguous element key.
  `synthGroup_list_agreement` gives this evidence directly from a
  successful check of two or more elements with an ambiguous element
  carrier and no expected key. It permits any hook and carrier hint.
  Empty literals can accept a key supplied by an enclosing type or
  another element. Only written elements enter the recursive checker.
  Intrinsic list suffixes introduce no new hook calls.
- `Locals.forward_self` and `Locals.forward_push` characterize legacy
  callbacks. `Hooks.runExpression_orElse`, `runGroup_orElse` and
  `runInstallKeys_orElse` preserve component order, including a first
  component's diagnostic.

For a bare global, the entire expected key can determine a substitution
into its original scheme. In a call, the reader gathers actual operand
keys. [Rank-one specialization](../../../Silmaril/Logic/Lem/Elaboration/Shape/Instance/Thms.lean)
solves their joint constraint without a result key hint. For example,
`id nested` preserves the operand's grouping. An annotation cannot
regroup its result or an unsigned export with missing evidence.

When a signed result or an explicit type annotation requires ambiguous
grouping, the checker requires independent evidence or an ordinary rule
that checks the result positions recursively. A delegated lambda with
grouped arguments and a uniquely grouped result leaves binder checking
to the adapter. Type abbreviations without keys, unsupported adapter
forms and undetermined type arguments can cause rejection of valid
source. There is no general source inference completeness or
principality theorem for grouped types. The [hook regressions](../../../Silmaril/Logic/Lem/Elaboration/Shape/SourceTests.lean)
cover checked installations, missing evidence, nested shadowing and
competing callbacks.

The parser fixes source grouping. Infix operators, including `::`, resolve
as ordinary values applied twice. List literals use `Core.Lists` directly.
An annotation such as `(17 : nat)` does not supply the `Num.Numeral`
instance that upstream requires. The initial model gives no source names
to its primitive symbols.

Selection follows the [target sets][targets]. Only OCaml is executable.
Unrestricted lemmas and theorems default to non-executable targets. Inactive
bodies are parsed but do not generate typed obligations. Their claim labels
and simple binding names are reserved. An inactive inline representation
of a local ASCII alias preserves its existing canonical identity.
An inactive plain `let` can also use a reserved spelling while its local
signature or numeric family is still pending, or when the signature is
type-only. The [upstream checker][source-alias] binds unrestricted ASCII
spellings to the original constant descriptor. `Scope.specAlias_iff`
requires the visible and exported spellings to agree on the local key.
`Action.inactive_specAlias` proves that this step only advances the cursor.
Early uses still fail, and a pending signature still needs an implementation.
The [two-file regression][absent-tests] checks both target selections and
rejects an alias shadowed by an open. Plain inactive bindings at already
implemented ASCII aliases still fail in this profile.
Inactive bindings with unknown scope effects fail. Backend fixity declarations for other targets leave the
source tree intact. Unlike the upstream multi-target checker, this profile
does not check consistency of inactive bodies. It requires every `val`
to have a definition on the selected target and rejects ASCII alias
collisions.

Adapted links additionally accept the Lem transformation target.
[Upstream][checker] installs implicit `lem_transform` for Lem as well,
and rejects target options on a transformation. Unrestricted source
ASCII aliases still affect lookup there. Renames use the raw target
selection from [Directives][directives]. Ordinary implicit bindings
continue to exclude the Lem target. This profile checks selected
obligations and has no document backend.

Completeness, sufficiency of the input-derived recursion limits,
and general agreement with upstream are unproved.

## Extending the linker

`linkSourcesWith rules carriers hooks sources` uses a fixed target, policy
and type interpretation. `linkFilesWith` accepts parsed files. To continue
from certified imports, pass a previous `DevelopmentWith` and new parsed
files to `linkAfter`. It retains the typed file chain, declarations and
claims of the initial development. An arbitrary pair of registry and model
does not suffice. The ordinary entry points use no adapter policy.

1. [Rules][world] describes the admissible source judgments. Its initial
   type namespace defaults to unqualified `unit`, `bit`, `char`, `string`
   and `numeral`. Initial types are visible without re-export. Their
   names alone supply neither values nor instances. `Basis.on M` supplies
   unnamed primitives interpreted by a specific model on its own carriers.
2. [Hooks.plan][hooks] sees the active declaration and preceding scope.
   Modules, target filtering and claims stay with the common linker.
   A [Publication][scope] advertises fresh values, types, constructors
   and source metadata. The typed installer must justify the same
   declaration and publication against the policy and return an
   `Extension`. The linker checks new symbols against pending signatures.
3. Expression hooks use the bounded recursive checker in the requested
   context. Return `none` to decline a node. A returned error commits to
   that diagnostic. `Rules.reserved` prevents a surrounding joint solve
   from consuming a form shared with the native fragment. `Checked.adapt`
   admits a policy rule. `Checked.adaptStep` also requires independent
   lowering derivations for every child judgment named by the rule.
4. An `Adapter` accepts a `Component` into the combined policy. Compose
   adapters with `Adapter.combine` at equal targets and carriers. Pass
   the result's `.hooks` to `linkSourcesWith`. The leftmost accepting
   hook wins. `part.includes hr hd` gives a `Pattern.Includes` for the
   component's primitive model. For a fixed model use
   `includeThrough (part.includes hr hd) (Basis.onSelf M)`. The same
   recipe works for pattern primitives. `w.dataIncludes hr hd` and
   `w.listsIncludes hr hd` cover syntax built into Core.

The [adapter tests][adapters] combine a singleton datatype, exhaustive
Boolean cases and a unit literal. They illustrate the common entry point.
The library, datatype, pattern, class, recursion, relation and directive
packages can contribute their own adapters to a standard policy without
introducing another parser or scheduler. Those packages are not implicitly
enabled by importing the linker.

### Checked declarations and metadata

A declaration hook can inspect [`s.sourceFile`, `s.block` and
`s.remaining`][scope]. File checking sets these from the actual file,
including during `linkAfter`. Nested modules start a new block and the
parent resumes after the module. Every declaration advances the position
once, including inactive declarations. Standalone scopes need not have
an input file.

Use the head and next element of `s.remaining` for adjacency. A
preparation pass could have seen different text with identical spans.
Given membership of an installation job in a completed build,
[`Build.install_site`][laws] recovers the input file and a lexical
`BlockIn` derivation. The block splits into a consumed prefix and
`s.remaining`, whose head is the full job declaration including its
span. The tail is checked from the post-installation scope and its jobs
belong to the build. This distinguishes even duplicate occurrences in
a supplied AST. A hook must still justify the semantics of any override.

The [declaration example][jobs] checks a Boolean inline binding using a
composed expression checker. It imports the result, adds an alternate
spelling, shadows the original unqualified name and evaluates the saved
expansion under its canonical key. The example policy is limited to
regression tests.

| Interface | Contract |
| --- | --- |
| `Publication.values` | Fresh local symbols. Each value must match any pending scheme. |
| `Publication.aliases` | Pairs of fresh spellings and canonical keys. The target must already exist or be supplied by the same publication. The alias does not create a global identity. |
| `Publication.pendingAliases` | Pairs of fresh spellings and local primary names. `Publication.alias_names` proves reservation and lookup in both tables for immediate and pending aliases of a valid publication. `Build.pendingAlias` recovers the preceding promise and its final exact scheme or numeric profile from the job. |
| `Publication.pending` | Optional name, ASCII spelling and lowered signature. Registration calls `Scope.specify`. A later job in that lexical block must discharge it. |
| `Publication.typeReservations` | Reserve class names against nominal types without creating nominal type constructors. |
| `Publication.metadata`, `subjects` | Record the original declaration in `Symbols.sources`. Metadata names are relative to the declaring path. Subjects are already canonical, including imported and module keys. Empty keys and empty components are rejected. |
| `Frame.bodyAt k`, `World.bodyAt k` | A `SavedBody` contains the scheme, symbol, lookup proof, closed expansion and its equality to the runtime symbol for every type assignment. Primitive slots have no automatic expansion. |

For a preferred expansion, use `Extension.replace w k b` where
`b : SavedBody w.runtime w.lookup k`. The preferred body is visible to
hooks via `World.inlineAt`. Original expansions remain in `Frame.bodyAt`.
`World.replace_frame` proves the entire frame stays equal.
`Extension.inlineAt` gives exact transport when the extension does
not replace that key. A different term must still agree with the
same symbol at every type assignment.

Use `Hooks.install` and `Rules.declaration` for direct judgments.
For judgments using expressions, supply `Rules.declarationStep` and
`Hooks.installStep`. The rule receives the predecessor frame, source
scope, original declaration, promised publication, successor frame and
a list of `DeclPremise` records. State the required scopes, types,
syntax and term correspondence in the rule. Call the supplied recursive
checker, take `Checked.declPremise` from each result, and return
`Installation.step` with evidence that **each** child lowers in the
predecessor world. This last premise is separate from the policy, so the
rule cannot use its own successor to justify its children.
`Hooks.runInstall` tries the step installer and then the direct installer
within a component. Component precedence still applies to both.
Proofs about an installation can use `i.direct hr (fun _ h => h)`
when the known policy retains the default (impossible) step rule.

Set `Rules.Note` to a payload type defined by the adapter. Construct
`Extension.note w (part.note hr payload)` to prepend an entry without
changing any symbols or meanings. Query `part.readNotes hr` for that
component's newest-first history. `Frame.Note` and `Frame.notes` expose
the typed history to independent predicates. A combined policy uses a
disjoint sum. The projection of an injected entry recovers that entry.
Notes persist globally. Check lexical visibility and canonical identity
before using a note or publishing an alias. A note never grants visibility.

`Build.pending` guarantees exact final scheme lookup for a registered
signature. `World.saves` identifies a new expansion and `Extension.body`
preserves it up to the symbol map. `Extension.notes_suffix` proves that
subsequent installations retain every old entry in order.
`Component.read_note` and `Component.read_suffix` give the corresponding
laws after projection to one component.

### Transparent types and numeric families

The [mixed client][mixed] parses a specification with an ASCII spelling,
checks a constrained length expression and imports it in a new file.
The same `nat` result type serves two different assignments with
different values. The test also exercises a transparent type with an
interleaved length parameter, a local type with the same spelling,
a renamed import and conflicting symbol tables.

- Use `Publication.typeBindings` for named [datatype entries][profiles].
  A transparent entry contains its expanded symbolic body. To expose a
  nominal type, also supply the head in `types`. Validation checks that
  the entry then denotes that exact head. Seed mixed built-ins with
  `Rules.typeBindings` and `builtins`. `Namespace.typeBindingAt` follows
  module paths and type shadowing independently of value shadowing.
- `TypeIn.binding` checks the order and counts of both parameter kinds.
  It specializes closed sizes and substitutes Core type arguments.
  The checker expands the symbolic type first. `Arg.expand_erase`, from
  `Numeric.Ty.erase_subst`, identifies the two results.
- Register `Publication.pendingFamily` with the name, optional ASCII
  spelling and `Numeric.Source.Signature`. The installer reads
  `s.pendingFamilies.lookup x` and, for an actual `val`,
  `s.familySpecs.lookup x`. The latter retains the source scheme and
  the namespace at its declaration. `Build.familySpec k` retrieves that
  pair by canonical key from the linked jobs.
- Advertise the primary spelling in `Publication.families`. Supply
  pairs of canonical keys and [numeric families][family] in
  `Primitives.families`. Both `World.familyAt` and `Frame.familyAt`
  return the family itself. An alternate spelling uses the same
  `aliases` field as an ordinary value. Installations reject duplicate
  family keys and overlap with ordinary values, even in private slots.

`Build.pendingFamily` gives final lookup at the two exact arities,
ranges and open body. `World.install_family` identifies a fresh batch
entry. `Extension.family` preserves its map through any extension.
`Extension.family_eval` preserves the runtime value for every assignment
satisfying the ranges and every assignment of ordinary type parameters.
`DevelopmentWith.validFamilies` and `family_key` prove that the keys
are well formed, unique in the table and absent from ordinary lookup
in every certified development. `Code.defn` requires freshness in both
tables. An adapter can use `World.compatibleNames` to check an ordinary
batch before choosing its interpretation. `World.batch_validFamilies`
proves this suffices even for noncomputable predicate interpretations.

`Build.install_origin` traces each installation to an active declaration
at its lexical path, including inside nested modules. Pending registrations
on a source `val` must preserve its primary and ASCII spellings.
`Build.familySpec_origin` connects a successful metadata lookup to that
source occurrence, its defining namespace, the actual installation job
and the exact final family profile. This identifies the original declaration
node and path. It makes no claim about uniqueness of source positions.

The adapter still has to establish admission, instance selection, and
the meaning of a definition. The generic linker neither solves ranges
nor generates source meanings for arbitrary primitive families.

### What the proofs require

`Build.adapted` connects a selected extension-only declaration to a
justified installation. `Build.specified` and `Build.defined` distinguish
ordinary lowering from a policy derivation. `Build.installed` preserves
each promised key and pending scheme through the tail of the file chain.
The claim correspondence and ordering laws also apply to adapted files.

[Extension.runtime_reduct][runtime] preserves the designated interpretation.
`Extension.includes` transports an existing inclusion, and
`Primitives.includes` gives one for an installed primitive batch.
Implementations must equal their reference on all symbols and type
assignments. Each policy must independently justify its reference and
source translation, including any backend implementation or additional
names it admits. A permissive policy supplies no such semantic guarantee.
`Claim.run` uses the designated runtime. `Claim.value` uses the generic
model, which may assign default values to external primitives.
`Certificate.run_sound` needs an internal HOL certificate and true
premises in the designated runtime.

## Verification

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Elaboration.Thms +Silmaril.Logic.Lem.Elaboration.Tests +Silmaril.Logic.Lem.Elaboration.Adapter.Tests +Silmaril.Logic.Lem.Elaboration.Adapter.Jobs +Silmaril.Logic.Lem.Elaboration.Adapter.Families +Silmaril.Logic.Lem.Elaboration.Examples.Thms +Silmaril.Logic.Lem.Surface.Tests'
python3 -B tests/lem/link.py
```

The [offline guards][tests] include shadowing, collisions, unavailable
targets, source ranges, typed function and list evaluation, and failures.
The [optional replay][replay] fetches the pinned revision into a temporary
directory. It needs Git, Python 3.10+, Make, OCaml, ocamlbuild, ocamlfind
and Zarith. An optional local Git repository path replaces the remote.
It compiles Lem's generated OCaml and compares **60 assertion values
across 18 developments**, including false results, and checks **64 matching
rejections** by the HOL-target compiler. This is a finite test of acceptance
and computation. The HOL rejection test does not compare diagnostic text.

The [instance client](../../../tests/lem/Instances.lean) uses `const`
from [Function][function], the class and unsigned `f` from [classes.lem][cls-src],
and tests 8, 9 and 35 from [basic_exprs.lem][expr-src]. It checks seven
scheme arities and six assertions on each target. An incompatible local
use, self-application and an unbound name must fail in the client.
The [parsed kernel examples][instance-ex] use arbitrary pointed carriers
and an arbitrary method supplied through a dictionary.

The [pattern replay](../../../tests/lem/patterns.sh) checks all three
branches of `genericCompare` on different argument types and runs
45 lexicographic comparisons at arities two through six. The composed
linker uses unmodified declarations selected from `basic_classes.lem`
and the full `bool.lem`. The same client also runs against the pinned
OCaml library. Neither replay runs a prover.

Two developments extract `not` and its assertions from [bool.lem][bool]
and `id`, `comb`, `flip` and `curry` from [function.lem][function].
They retain or omit the four function signatures and use the test case
adapter on a three-file client. Grouping of bare symbolic operators has
separate Lean guards because the pinned OCaml backend emits invalid
binding syntax for those unrenamed operators. See the [library audit](lem.md)
for complete roots and first diagnostics. The stock linker currently
stops at an active directive on all 30 HOL library closures.

[implicit]: ../../../Silmaril/Logic/Lem/Elaboration/Resolve/Defs.lean
[infer-laws]: ../../../Silmaril/Logic/Lem/Elaboration/Resolve/Thms.lean
[instances]: ../../../Silmaril/Logic/Lem/Elaboration/Resolve/Instances/Thms.lean
[instance-ex]: ../../../Silmaril/Logic/Lem/Elaboration/Resolve/Instances/Examples.lean
[local-scope]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1673-L1711
[cls-src]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/backends/classes.lem
[expr-src]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/tests/ident_backend/basic_exprs.lem
[world]: ../../../Silmaril/Logic/Lem/Elaboration/World/Defs.lean
[runtime]: ../../../Silmaril/Logic/Lem/Elaboration/World/Thms.lean
[hooks]: ../../../Silmaril/Logic/Lem/Elaboration/Adapter/Defs.lean
[scope]: ../../../Silmaril/Logic/Lem/Elaboration/Scope/Defs.lean
[jobs]: ../../../Silmaril/Logic/Lem/Elaboration/Adapter/Jobs.lean
[adapters]: ../../../Silmaril/Logic/Lem/Elaboration/Adapter/Tests.lean
[bool]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/bool.lem
[function]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/function.lem
[api]: ../../../Silmaril/Logic/Lem/Elaboration/Defs.lean
[laws]: ../../../Silmaril/Logic/Lem/Elaboration/Thms.lean
[file]: ../../../Silmaril/Logic/Lem/Elaboration/File/Defs.lean
[sig]: ../../../Silmaril/Logic/Lem/Elaboration/Signature/Defs.lean
[expr]: ../../../Silmaril/Logic/Lem/Elaboration/Expression/Defs.lean
[layout]: ../../../Silmaril/Logic/Lem/Elaboration/Layout/Defs.lean
[code]: ../../../Silmaril/Logic/Lem/Elaboration/Code/Defs.lean
[tests]: ../../../Silmaril/Logic/Lem/Elaboration/Tests.lean
[example]: ../../../Silmaril/Logic/Lem/Elaboration/Examples/Thms.lean
[example-proof]: ../../../Silmaril/Proofs/Logic/Lem/Elaboration/Examples.lean
[beta]: ../../../Silmaril/Logic/Lem/Core/Examples.lean
[syntax]: ../../../Silmaril/Logic/Lem/Surface/Syntax/Defs.lean
[replay]: ../../../tests/lem/link.py
[lem]: https://github.com/rems-project/lem/tree/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
[deps]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/module_dependencies.ml
[driver]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L404-L455
[imports]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend_common.ml#L343-L354
[checker]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml
[context]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck_ctxt.ml
[targets]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/target.ml

[directives]: ../../../Silmaril/Logic/Lem/Directives/Defs.lean
[profiles]: ../../../Silmaril/Logic/Lem/Elaboration/Scope/Profiles.lean
[family]: ../../../Silmaril/Logic/Lem/Numeric/Link/Family.lean
[mixed]: ../../../Silmaril/Logic/Lem/Elaboration/Adapter/Families.lean
[body-check]: ../../../Silmaril/Logic/Lem/Elaboration/Code/Check.lean
[maybe-compare]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/maybe.lem#L60-L65
[either-compare]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/either.lem#L59-L65
[annotations]: ../../../Silmaril/Logic/Lem/Elaboration/Code/Annotations.lean
[generic]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/basic_classes.lem#L198-L204
[tuple-grammar]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L273-L291
[tuple-arity]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1477-L1481
[free]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L721-L736
