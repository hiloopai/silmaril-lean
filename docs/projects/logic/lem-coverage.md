# Lem language and proof coverage

**The mathematical translations cover arbitrary checked developments.
Source typing and meaning do not yet cover the whole language.** The
[graph and compilers](#which-models-and-which-proofs) start with typed
terms in an admitted environment. A raw syntax constructor, a successful
link and a proof about the resulting Core term answer different questions.

For a construct to count as covered here, one must be able to start with
the original declaration in a file, justify its typing in the actual
import scope, recover intrinsic syntax, and give it a meaning that survives
linking and lowering. This includes **every** legal instantiation and
environment, subject to stated model and domain conditions. Evidence may
be supplied by hand. The [shallow interface](lem-shallow.md) should expose
the resulting Lean values and propositions. Use [Standard](lem-standard.md)
to load sources. See the [library audit](lem.md) and [pinned tests](lem-positive-tests.md)
for observations on particular inputs.

## Which language?

Section numbers follow the [manual at Lem 3802cb04][manual]. The
[Cambridge edition][cambridge] differs in installation instructions. The
[syntax guide](lem-surface.md#reference) records both hashes and maps §7
to the pinned grammar. Three distinctions matter when extending the proofs.

* The [Ott description][ott] includes typing rules as well as syntax. It
  leaves numeric scope and constraints unfinished and comments out the
  top-level relation rule. Its hex/bin literal rules produce bit vectors.
  The active [lexer][lex] and [parser][parser] produce numerals instead.
  [Typing][lit] adds a numeral constraint and extra ordering and subtraction
  constraints in patterns. §7.12 has no corresponding parser production.
* §6.2.2 prescribes a preceding `val` for target-specific definitions.
  The [checker][specs] comments out that rejection for a fresh name and
  checks overlaps and types on subsequent definitions. For example, the
  pinned compiler accepts `let {hol} x = true` with `-hol`.
* The [driver][driver] checks selected backends together. It then
  [transforms][trans] and [renames][rename] for each backend. Standard
  fixes **one** selection before either prover lowering. With
  `val x : bool`, `let {hol} x = true`, `let {isabelle} x = false` and
  `assert {hol; isabelle} p : x`, the two source selections give opposite
  observations. Cross-target compatibility of interfaces and equality of
  bodies are different obligations. The [paired checker](lem-cross-target.md)
  checks joint availability and canonical class qualifications.
  [`CrossTarget.Linked.grouped`][paired] recovers common grouping
  evidence for an ambiguous split body with both profiles present.

The acceptance sets differ in both directions. For example, the
[pinned assertion check][pin-assert] rejects free type variables in
`assert p : (fun (g : 'a -> 'a) -> true) (fun x -> x)`. It accepts the
corresponding lemma. Silmaril can retain both as schemas.

## Where the source rules stop

Save any example in the middle column as `demo.lem`. Lem 3802cb04
accepted each file and emitted output with `-hol` and `-isa` separately.
Only Isabelle selects the mixed-class body. At [the tested revision][baseline]
the Lean parser accepted each file and default `Standard.linkSources`
declined both selections. The last column identifies a restriction in the named rules
for the **original syntax**. The [existential example below](#keeping-the-map-current)
proves one such restriction in Lean.

Start with the term and binder rules (priority 1). Then extend
the declaration and group equations (priority 2) and the recursive
type interpretation (priority 3). These examples are not exhaustive.

| Priority and form | Separating source | Supported case and remaining obligation |
| --- | --- | --- |
| 1 · Holes in product types (§§7.3, 7.5) | `let t = ((true,false,true) : _ * _ * _)` | [`TypeIn`](../../../Silmaril/Logic/Lem/Elaboration/Signature/Defs.lean) has no wildcard rule. [`PartialDomain.FitsIn`](../../../Silmaril/Logic/Lem/Elaboration/Signature/Partial.lean) requires unambiguous tuple grouping. [`TupleShape.clear`](../../../Silmaril/Logic/Lem/TupleShape/Defs.lean) rejects every right-nested product. Retain the flat tuple key when instantiating the holes. |
| 1 · Existential at a varying length (§§7.5, 7.11) | `lemma p : exists f v. (f : vector bool ''n -> bool) v` | [`MatrixScope`][claim-closure] must keep the existential inside the matrix. [`Numeric.Source.LowersIn`](../../../Silmaril/Logic/Lem/Numeric/Source/Expression.lean) has no quantifier rule. Extend the [claim family][size-file] to interpret the original existential at **each** width. |
| 1 · Shadowing in a representation (§8.2) | `type token = \| X`<br>`val f : bool -> bool`<br>`declare hol target_rep function f X = X`<br>`declare isabelle target_rep function f X = X`<br>`assert p : f true` | The [pin][pin-rep] binds each formal as a local variable at the declared argument type. [`formalsOK`][template] forbids constructor names. Check the local Boolean `X` without changing the interpretation of `X` in ordinary patterns. |
| 2 · Curried mutual clauses (§7.14) | `val f : forall 'a. list 'a -> bool -> bool`<br>`val g : forall 'a. list 'a -> bool -> bool`<br>`let rec f [] b = b`<br>`and f (x :: xs) b = g xs b`<br>`and g [] b = false`<br>`and g (x :: xs) b = f xs b` | [`Written.jobs` and `At.unary`][rec-written] require one formal per head. [Interleaved clauses](lem-recursion.md#reading-the-original-clause-bodies) use an independent peer. [Higher-order groups](lem-recursion.md#mutual-higher-order-recursion-at-shared-type-parameters) use one body per name. Keep both formals and repeated names in the simultaneous equations. Each call shortens the list. |
| 2 · Size-polymorphic representation (§§7.8, 8.2) | `val f : forall ''n. vector bool ''n -> bool`<br>`declare hol target_rep function f v = true`<br>`declare isabelle target_rep function f v = true`<br>`assert p : f [\|true\|]` | [`PlainPromise`][template] excludes length quantifiers. The [numeric declaration rule](../../../Silmaril/Logic/Lem/Numeric/Adapter/Declaration.lean) accepts a plain binding in this role. Reuse [inactive RHS typing](../../../Silmaril/Logic/Lem/Directives/Inactive/Family/Defs.lean) and prove the selected definition’s equation at every permitted width. |
| 2 · Mixed class constraints (§§7.8, 7.15–17) | `class (D 'a) val pick : 'a -> bool end`<br>`class (C ''n) val run : vector bool ''n -> bool end`<br>`val test : forall 'a ''n. D 'a, C ''n => 'a -> vector bool ''n -> bool`<br>`let {isabelle} test x v = if pick x then run v else false` | [Ordinary constraints][class-in] in [numeric signatures][numeric-needs] accept only type predicates. The [length-class rule](../../../Silmaril/Logic/Lem/Numeric/Class/Qualified/Signature.lean) accepts only length predicates. Carry both dictionaries in source order, specializing the second at the bound width. |
| 3 · Recursive field at a changed parameter (§§6.3, 7.7) | `type fan 'a = Stop \| Children of ('a -> fan (list 'a))` | The [indexed rule][label] permits changing parameters but restricts function inputs in recursive fields to [closed Boolean products](lem-datatypes.md#positive-function-results). [`Branching`](isabelle-hol.md#function-fields-with-infinite-domains) allows infinite domains but keeps the parameters fixed. The constructor and fold need a child at `list 'a` for each input of type `'a`. |

For both representation examples the pin prints the assertion as `T`
(HOL4) or `True` (Isabelle).

<details>
<summary>Recheck of the eight original examples on both selections</summary>

The [original comparison](https://github.com/hiloopai/silmaril-lean/blob/66ef8ee0b11a6f177527ffd185cd45b155dee421/docs/projects/logic/lem-coverage.md#where-the-source-rules-stop)
used [c4628321e4](https://github.com/hiloopai/silmaril-lean/tree/c4628321e4eb0a418b6633eb15308dfbda603d43).
The recursive type row contained two separate files. The pin accepted all
nine. The default linker declined each. On replay at
[9b0ea35ab1](https://github.com/hiloopai/silmaril-lean/tree/9b0ea35ab153aef06ffe0fa40328c0ed39e43b3e)
the four files marked **Default** passed `Standard.linkSources` and
`Whole.reportLinked` accepted every job. The other five still failed
default linking at that revision. Both selections agreed on every row.
Reading a claim leaves its truth to prove.

| Complete `demo.lem` | Outcome and source evidence at the recheck |
| --- | --- |
| `val f : bool -> bool`<br>`declare hol target_rep function f x = x`<br>`declare isabelle target_rep function f x = x`<br>`assert p : f true` | Default. The selected body discharges the signature. |
| `let (f,g) = ((fun x -> x),(fun x -> x))`<br>`let u = f ()`<br>`assert p : f true` | Supply the unused type argument at the assertion. The default fails to infer it. |
| `let f x = ((x,x) : _ * _)` | Default. The two holes can be instantiated independently before checking the body. |
| `let apply f x = f x`<br>`let rec flip b = if b then false else apply flip true` | Supply the [higher-order proof](#explicit-witnesses-and-limits-of-automation). Replacing the final `true` by `b` admits two solutions. |
| `val f : forall 'a. list 'a -> bool`<br>`val g : forall 'a. list 'a -> bool`<br>`let rec f l = match l with [] -> true \| x :: xs -> g xs end`<br>`and g l = match l with [] -> false \| x :: xs -> f xs end` | Default. The two functions share a parameter and both calls shorten the list. |
| `type tree = Leaf \| Fork of (bool -> tree)` | Default. The [indexed model](lem-datatypes.md#positive-function-results) covers both Boolean inputs. Removing `Leaf` leaves no finite tree. |
| `type nest 'a = Stop \| More of 'a * nest (nest 'a)` | At this revision, supply a realizing model to the [nested type linker](#nested-type-arguments-77). |
| `class (C ''n) val run : vector bool ''n -> bool end` | The [length-class supplement](lem-numeric.md#classes-indexed-by-a-length) reads the header. The file supplies no instance. |
| `lemma p : forall f v. if (f : vector bool ''n -> bool) v then f v else true` | Use the [sized claim reader][size-file]. The [proof](../../../Silmaril/Logic/Lem/Shallow/Sized/Tests.lean) covers every natural length. |

</details>

Nearby cases have the following source proofs.

* [`Linked.definesPromise`](lem-directives.md#defining-a-value-with-its-representations)
  recovers a pure implementation of an ordinary `val` in the same block.
  With `val f : bool -> bool` in the parent and both `f x = x` directives
  in a child module, [`Forward.linkSources`](lem-directives.md#constrained-signatures-and-implementations-in-another-block)
  connects the sites at `["Demo","f"]`. The outer assertion `f true` holds.
  `Equation.models` covers all type and dictionary arguments in
  models admitted along the definition and suffix.
  `Equation.eval` also needs a matching source tree and the data, list
  and expression laws in the lexical reduct. The supplement declines
  both representation examples.
* [Uniform list groups](lem-recursion.md#uniform-polymorphic-list-groups)
  allow function results. With common ordered type parameters,
  unchanged recursive instances, checked descent and standard data
  and list operations, `Written.Inputs.group_iff` identifies the unique
  table satisfying the written clauses at every assignment.
  [The client](../../../Silmaril/Logic/Lem/Recursion/Source/Written/UniformTests.lean)
  proves its claims for both selections.
  For [fresh mutual names](lem-recursion.md#fresh-mutual-list-names),
  Standard can propose the missing schemes or check supplied ones.
  `Written.named_targets_iff` retains the public keys and characterizes
  the equations in the final reduct. This checks a typing without a
  claim of principal inference. The [HOL4 realization theorem](../../../Silmaril/Logic/Lem/Recursion/Targets/Thms.lean)
  uses a separated type library and injective symbol names.
* [Length-constrained definitions](lem-numeric.md#signatures-constrained-by-a-length-class)
  can also have ordinary type parameters. Keep just class `C`, use
  `val test : forall ''n. C ''n => vector bool ''n -> bool` and
  `let {isabelle} test v = run v`. `Numeric.Class.standard` admits
  this definition on Isabelle. Use
  [`Numeric.Class.Whole.reader`](lem-numeric.md#reading-a-complete-link-with-length-classes)
  for original operands and their installation equations.
  The supplement declines the mixed signature.
  Removing the target restriction from the mixed example exposes
  an [unimplemented transformation](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/def_trans.ml#L555-L560)
  when the pin prepares HOL4 output. Isabelle emits both dictionaries
  in the written order.
* [Partial annotations](lem-elaboration.md#joint-inference-with-written-types)
  retain independent holes. `Duplicate.f_eq` proves the equation of
  `let f x = ((x,x) : _ * _)` at every pointed carrier.
  `Annotation.Fits` requires either full formation or a recoverable
  template. An alias that erases a hole also fails that requirement.
* [Polymorphic pattern exports](lem-patterns.md#polymorphic-pattern-exports)
  share the initializer's quantifiers. Follow
  `let (f,g) = ((fun x -> x),(fun x -> x))` and `let u = f ()` with
  `let p = f true`. Both selections read all three jobs. With
  `assert p : f true` instead, inference fails. Supply the instance
  `[bool, τ]` in the claim's preceding world. For **any** ground
  Core type `τ`, [`Read.ordinary?`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Thms.lean)
  recovers the original tree and the checked assertion evaluates to
  true. This is a search limitation. The pin rejects the analogous
  polymorphic local let.
* For mutual nesting inside recursive arguments, the [unary
  rule](#nested-type-arguments-77) covers only iterations of one head.

### Explicit witnesses and limits of automation

* **Higher-order recursion (§§6.2.4–5).** [`Reifies`][reify] and
  [`Demand`][demand] handle saturated recursive results. Passing the
  function itself in `if b then false else apply flip true` has a
  [proof-supplied installation](lem-recursion.md#passing-the-recursive-function-as-an-argument).
  `Flip.equation_iff` uses both exports. The preceding `apply` equation
  and rank of `true` below `false` give uniqueness. With `apply flip b`
  there are two distinct solutions. Standard declines both files.
  [Mutual higher-order groups](lem-recursion.md#mutual-higher-order-recursion-at-shared-type-parameters)
  admit one ordinary RHS per name with a supplied proof at every common
  type assignment. [Unique solutions](lem-recursion.md#installing-a-unique-solution)
  allow a rank on further arguments (`carry`) or agreement with a total
  demand group (`guardbit`). `Solution.graph_iff` retains the original
  domain. `Pick.cyclic_solution_iff` and `Pick.domain` separate uniqueness
  on a singleton carrier from termination.
  [Different public schemes](lem-recursion.md#different-public-type-parameters-in-one-recursive-group)
  can omit or reorder the local type parameters. By `Family.realizes_iff`
  the local tables give one public model iff each member's function
  stays fixed whenever its own type assignment stays fixed. The linked
  example includes a monomorphic member and a nonunique looping variant.
  [Signed dictionary groups](lem-mutual-classes.md) can permute a common
  set of type parameters and class constraints. Both installation rules
  require one body per name and unique total solutions. Mixed symbolic
  lengths remain open.
* **Model obstruction.** For the §9.2 tree with a field
  `set ('a * tree 'a)`, [`FullSet.noNode`](lem-datatypes.md#trees-with-a-full-set-of-children)
  rules out an injective constructor for a nonempty label type and
  full powerset. Type formation succeeds. A finite-set interpretation
  would change the premise. More search cannot supply the missing model.
* **Abstraction and signatures.** Ordinary higher-order lambdas and
  top-level polymorphism have direct meaning. An [opaque type](lem-shallow.md#supplying-an-opaque-type)
  can use a supplied unsized pointed carrier, or a checked
  [type substitution](lem-directives.md#source-type-substitutions).
  An unused `val f : bool -> bool` can use the opt-in
  [signature-block policy](lem-elaboration.md#opting-in-to-a-signature-block).
  Its [Whole reader](lem-elaboration.md#whole-reconstruction-of-a-signature-block)
  checks the identity transition and preserves every interpretation.
  An empty representation or an inactive sibling can justify a type-only
  slot. None of these gives a missing value at an active use.
* **Length claims (§7.11).** [Ordinary closure][claim-closure] has
  one context. [`lem_sizes%`][size-file] reads a claims-only file.
  [`lem_standard% … including_sizes`](lem-shallow.md#interleaved-claims-in-a-complete-source-batch)
  also handles mixed files. Put `let ok = true` before the
  [length lemma below](#keeping-the-map-current) and replace `else true`
  with `else ok`. With full predicates both selections admit a proof
  by cases on `f v`, for every length including zero. Moving binders
  into the context requires an unrestricted leading `forall` and
  recoverable domains. The default checks bounds at every size.
  Name restrictions require the ordinary route. For the existential,
  both selections accept width `2` with full predicates. At any width
  the constant true predicate and constant false vector witness the
  mathematical proposition. Deriving the sized source matrix is the
  [missing step](#keeping-the-map-current).
* **Indefinite or partial behavior.** [`Standard.fullPredicates`](lem-sugar.md)
  supplies mathematical quantification over arbitrary carriers, including
  functions. [`Function_extra.THE`](lem-structural.md#two-meanings-of-the)
  returns a witness only for a singleton solution set. HOL4's printed
  option selector has a different scheme. A [scoped completion](#containing-policies)
  gives a chosen result on a pattern miss. A partial recursive solution
  licenses a result on its domain. For an exhausted
  [recursive list search](lem-recursion.md#reading-the-partial-search-in-whole),
  every result is compatible with the rows. The designated solution
  uses the carrier point.
* **Search.** Principality for the [implicit fragment](lem-inference.md),
  a successful [expression reader](lem-expression-reader.md), finite
  coverage, dictionary search, length solving and termination checks have
  distinct domains. A timeout or failure to infer a type, shape, measure
  or witness leaves the corresponding declarative question open.

[baseline]: https://github.com/hiloopai/silmaril-lean/tree/9b0ea35ab153aef06ffe0fa40328c0ed39e43b3e
[template]: ../../../Silmaril/Logic/Lem/Directives/Linker/Declaration.lean
[reify]: ../../../Silmaril/Logic/Lem/Recursion/Reify/Defs.lean
[demand]: ../../../Silmaril/Logic/Lem/Recursion/Demand/Defs.lean
[rec-written]: ../../../Silmaril/Logic/Lem/Recursion/Source/Written/Thms.lean
[size-file]: lem-shallow.md#claims-quantified-over-vector-lengths
[pin-rep]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2698-L2814
[numeric-needs]: ../../../Silmaril/Logic/Lem/Numeric/Adapter/Constrained/Signature.lean
[label]: ../../../Silmaril/Logic/Lem/Datatype/Indexed/Defs.lean
[class-in]: ../../../Silmaril/Logic/Lem/Classes/Source/Defs.lean
[pin-assert]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2589-L2642
[claim-closure]: ../../../Silmaril/Logic/Lem/Elaboration/Code/Claims.lean

## From text to typed imports

| Boundary | Evidence | What remains to establish |
| --- | --- | --- |
| Text → raw file (§7) | [`tokenize_stream`, `tokenize_error`][lexer] certify physical ranges, EOF and scanner progress. [`parseFileNamed_grammar`][program] characterizes acceptance of an exact located file by successful lexing and a nonempty series of mixed declarations up to EOF. The [C1 certificate](lem-surface.md#c1-status-of-numbered-file-derivations) checks the complete tree against all 376 numbered rules. Every successful file parse admits a witness. [Linked inputs](../../../Silmaril/Logic/Lem/Elaboration/Grammar/Thms.lean) inherit numbered syntax in source order. | Prove equivalence of scanning, semantic actions, LR choices and diagnostics with upstream. |
| Tokens → types and patterns (§§7.1, 7.3–4) | [`ty_whole_iff`][type-end], [`length_whole_iff`][parse-length] and [`pat_whole_iff`][pat-end] characterize complete intervals through EOF after tokenization. The numbered correspondence includes patterns and expressions on scanned input. See the [parser tests](../../../Silmaril/Logic/Lem/Surface/Tests.lean) and [differential checks](lem-surface.md#verification). | Preserve source grouping and instance selection through elaboration. |
| One file (§§6.1, 7.10, 7.17) | [`TypedFile`][files] retains the raw file as an index. [`Layout`][layout] relates declarations to a scope and ordered jobs. [`Code`][code] checks those jobs over the preceding world. [Lexical projection](#public-names-across-different-elaborations) derives ordered exports and privacy before code generation. | Agreement with upstream scope effects for every declaration, including inactive definitions, aliases, restricted names and overlapping adapters. |
| File chain (§§3.2, 5, 6.1) | [`File.mem_imports_iff`][imports] covers top-level source requests. [`Build.ordered`, `obligations_eq`, `Extension.lookup`][elab] give dependency order, claim provenance and persistence. `Build.perm` retains every input. [`linkAfter_continues`][standard] preserves old claims given a successful continuation. | Supply the closure and compatible carriers. The scheduling result below assumes all inputs supplied. File search and agreement with upstream selection remain separate. A blocked dependency leaves its client untested. |
| Resolved → typed term (§§7.1, 7.3, 7.5) | [`Resolved`][resolved] fixes locals and globals before inference. [`Lowers`][lowers] relates a source node to explicit `Core.Linked` syntax. [`hasType_iff_infer`, `Term.recover_erase`][core] give exact recovery between extrinsic `HasType` and intrinsic `Term`. | Erasure recovers the linked term. It cannot recover spelling, grouping, sugar or inactive declarations. See [whole-source typing](#typing-every-selected-source-site). Full manual coverage, elaboration completeness and preservation of an independent whole-language evaluation relation remain open. |

[Standard.linkSources][stddefs] retains the parse equation, inputs and
typed file chain. `Standard.linkFiles` starts with supplied ASTs. Scheduling uses
import roots. [Visibility][driver] uses full paths and transitive imports.
For instance, `import A.N` alone can request file A without bringing A
into scope. Use `import A` then `open A.N`.

[Core.Linked][syntax] indexes variables by binder depth and fixes each
global's scheme, symbol and type arguments. Applications can still be
ill-typed. `Core.Term` also indexes the context and result type.
`Inference.forget` removes lambda domains and instance arguments to
give the implicit tree. Each source claim carries a checked term in its
original world and an extension mapping it into the final fragment.

### From one typed file to linked syntax

Use [`Reconstruction.File.Typed`][recon-def] with the original file, target
and import registry. The candidate supplies scopes, jobs, world boundaries
and `Core.Linked` trees. A definition must lower from **this source** at
an admissible scheme and a fresh key. [`equation_iff`][recon-eq] proves
these conditions determine a unique next world. Principality and ambiguity
are expressed as propositions about extrinsically typed instances. A schema
needs its original closure, parameters and matrix. An installer needs
the policy rule, any required premises and the promised publication.

[`Batch.typed_iff`][recon] characterizes independently typed candidates
by unique reconstruction of an actual `Build`. Both round trips are
equalities at the job, file, chain and batch levels. `Chain.cut` splits a
typed development at any file boundary. `Chain.typed_append_iff`
requires the suffix to start at the prefix's exact exports and world.
`Batch.link_recover` proves that [renaming the erased bodies][recon-link]
computes the linker's symbol map and **all** its obligations in order.
[`Batch.source_iff`][recon-src] requires the character grammar
and the mixed declaration grammar through EOF for each named input in
its original position. Locations count UTF-8 bytes over Lean strings.
[`parsed_after`][recon-std] decomposes successful `Standard.linkAfter`
calls. `goal_holds` gives satisfaction under reduct for any interpretation.
`Batch.goal_targets` relates validity in the induced HOL4 and Isabelle
institutions to the original universally closed goal in the pinned runtime.

Import [`Silmaril.Logic.Lem.Reconstruction.Meaning.Thms`][recon-meaning]
for the complete source interface.

- Given a prepared policy, `List.Forall₂ FileGrammar ss fs` and
  `b.Typed p.rules.target fs`, `b.standard p hf hb` recovers a
  `Standard.Linked`. Use `Batch.standard_eq` to identify it with a
  computed result by comparing erased candidates.
- `linkSources_meaning` takes a successful run with any profile. It
  recovers preparation, the priority schedule, the exact result and its
  ordered projection. `linkAfter_meaning` gives the grammatical and
  independently typed suffix, its schedule over the prefix registry,
  composition of the symbol maps and goals, and bijective model reduct.
  This uses one fixed plan. A fresh link of the concatenated inputs
  could choose another plan or schedule.
- `Batch.source_value` takes a selected plain binding, its extracted
  RHS and a public path resolving to its canonical key. An ordinary
  definition yields a successful native lookup and an evaluation equation
  at every type assignment. Installer cases carry the separate `Adapted`
  judgment. `ordinary_value` takes direct evidence of a definition.
- `Batch.source_claim` takes a selected claim in the original files,
  including nested blocks. It locates that obligation and its closed
  projection and identifies both target entailments with runtime truth
  at the declaration. These are the induced models of one development.

[The three-file example][meaning-ex] supplies a relay before its
dependency, resumes with a client and recovers the same linked object.
It proves the polymorphic equation through a module alias and refutes
the client's projected assertion in the induced Isabelle institution.

[The import proof][recon-ex] constructs both files independently, forces
the exact reference for `Dep.flag` and identifies the computed
`linkSources` result. Substituting the equal-valued literal `true`
fails source typing. [The adapter test][recon-test] links a datatype,
a polymorphic identity, a schema and a match.

The candidate retains global identities, instance arguments, binder
domains and installer extensions. Worlds can contain saved intrinsic
bodies and primitive implementations. Adapter rules may use intrinsic
premises. Recovery requires typing evidence and the original source.
Deriving witnesses for every manual construct, resolving all implicit
choices and proving that the executable linker finds them remain open.

### Typing before lowering and exact syntax erasure

The [source judgments](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Defs.lean)
follow the ordinary rules of `Elaboration.Lowers` for §§7.1, 7.3 and
7.5. `Expression.Typed known ns ps X ls Γ e a` asks whether the
original node has type `a`. It needs a lexical namespace, parameter
and local scopes, a predicate on canonical keys and schemes, and the
extra forms `X`. It needs no proposed Core body, inference run, model
or backend. This permits typing a reference against a specification
before an implementation exists. `ordinary ps` adds no rules.

| Projection | Precisely what survives |
| --- | --- |
| [`typed_iff_source`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Thms.lean) | At a lookup realizing those schemes the typing derivation has an intrinsic tree. Forgetting the tree returns the exact located expression. The tree records explicit global instances and binder types. It retains infix spelling, all tuple boundaries and the original heads of curried and local bindings. |
| [`File.Typed.source_unique`, `sources_eraseBuild`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Files.lean) | The final scopes in erased files recover the entire original files, including inactive declarations and text. This projection reads no file index. Its order is the link order. Original input order requires the separately retained inputs. |
| [`lowers_iff`, `checked_tree`, `no_decoder`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Thms.lean) | Valid trees with installed clauses emit exactly the existing lowerings. Each ordered child must reproduce the exact term inspected by the rule in its earlier frame, mapped to the present one. Even a closed Boolean lowering cannot recover its source parentheses. |

`Tree.denote` evaluates the ordinary constructors directly. It
uses the model only for references and a separate shallow handler for
extra forms. `Tree.eval_emit` and `linked_eval` require the designated
data and list primitives and a local `Realizes` law on the admitted
extension instances. Across files these hypotheses concern the reduct
of the later model. [`ordinary_denotation`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Linked.lean)
identifies public shallow lookup with that value for every assignment,
given a policy-enabled build, `Defines` and a resolving export. The
[qualified import example](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Tests.lean)
types the original reference using only its supplier's scheme. Changing
the interpretation while dropping the defining equation changes its truth.

To add a source rule, give its exact parent and ordered child sites in
`Forms`. Each has its own locals and result type. A handler receives
**open** child meanings, so a branch can use the values its pattern
binds. [`Forms.sum`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Profiles.lean)
retains the chosen rule at each occurrence. `Licensed.sum` and
`Realizes.sum` combine component laws, including mixed descendants.
They require no agreement between alternative derivations of the same
raw term. [`Installed.interpret`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Installed.lean)
uses the given adapter output under reduct. Its law checks transport.
Independent correctness of that output requires a source clause and a
proof of agreement with it.

When moving a derivation under new binders, use
[`Tree.weaken`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Weakening.lean).
For ordinary syntax `UsesOnly (· ≠ x)` excludes free references to the
new name, including the roots of qualified paths. Inner binders can
shadow it. `weaken_emit` gives the exact Core renaming before beta
reduction. `denote_weaken` needs no primitive equations and holds
for any value of the new variable. An extension can give a
[plan](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Renaming.lean)
that specifies the moved rule and the scope change at each child.
`move_emit` uses compatibility at those occurrences. `move_lowers`
also needs licensing. `denote_move` uses realization in the chosen
model and the original admission conditions. Arbitrary adapter rules
need not be stable under weakening. The [shadowing regression](../../../Silmaril/Logic/Lem/Reconstruction/Expression/ScopeTests.lean)
contrasts inserting a bound name with capturing a free one.

The [active expression and pattern syntax](lem-surface.md#language-coverage)
has raw counterparts. Ordinary typing uses rank-one Core types and does
not enforce all [source shape](lem-classes.md#grouping-on-original-typed-expressions),
binder, class and length restrictions. The
[construct map](#obligations-by-construct) identifies specialized
profiles and the laws needed to interpret them.

### Typing every selected source site

Use [`Reconstruction.Whole.Thms`][whole] with a fixed candidate, target,
registry and [profile][whole-def]. `fileTyped_iff` and `batchTyped_iff`
characterize existence of intrinsic source trees by two checks. The
original candidate must type. Each scheduled job must also have a
declarative source derivation in its preceding world. The latter check
does not ask whether inference succeeds or whether a target model exists.

* `FileTree.erase_eq` rebuilds the original located declaration blocks
  with the file name and text. `ChainTree.get` projects a file by index
  in dependency order, including its imports and both worlds.
  `BatchTree.input_permutation` accounts for the input order.
* `ChainTree.jobs_eq` and `operands_eq` give list equalities with the
  actual jobs and the [independent traversal of the selected AST][whole-syntax].
  They preserve multiplicity and order. `FileTree.position` ties a job
  index to its exact declaration, checked rule and matching tree.
  Ordinary definitions use `bindingRhs`, including the original parameters
  and annotations. A schema uses `Closes` on the written claim and
  types the displayed matrix in its own context.
* [`Alignment`][whole-match] additionally checks the emitted term,
  every form condition and the installation law on the chosen trees.
  `build_ready_iff` says exactly when a checked build admits these
  witnesses. [`Reader.covers`][whole-read] is a sufficient executable
  test. It calls existing term readers and an installation callback.
  Declining leaves existence open. `BatchTree.matches_append` composes
  certificates over the same profile and exact intermediate exports and world.
* [`goals_eq`][whole-meaning] projects precisely the linker's ordered
  obligations. `GoalTree.holds_iff` identifies satisfaction with the
  chosen source denotation at **all** type and local assignments if the
  lexical reduct interprets data, lists and the admitted forms correctly.
  `GoalTree.targets` specializes to the two induced rooms with pinned
  imports. [Admission by equations](lem-standard.md) and validation of
  varying primitive interpretations remain separate.

#### Reading a Standard link

Import [`Reconstruction.Whole.Standard`][whole-standard]. After
`Standard.linkSources` succeeds with `d`, use `Whole.readLinked? d`.
It returns `none` at the first uncovered job. On success,
`u : Whole.Certificate (Whole.standardReader d.prepared) d.development`
has the following projections.

* `u.readings` is executable data in dependency order. For each ordinary
  definition or claim matrix, [`Saved.Reading`][whole-readings] retains
  the exact issued term, the reader result and the equality `read`.
  `Saved.Reading.unique` fixes that result for this reader and saved term.
* `u.tree` gives the whole intrinsic syntax. `u.matches` proves agreement
  with the original script. Extraction uses classical choice for checked
  declaration blocks and existential installation witnesses. It copies the
  expression trees directly. Installation callbacks need not compute an
  infinite table of operand trees.
* `Whole.goals d.development u.tree u.matches` projects the original
  claims. [`Guarded.targets`][whole-guarded] supplies their form laws in
  the designated runtime. It identifies truth of each source matrix,
  universally closed over its types and locals, with entailment in the
  HOL4 and Isabelle/HOL rooms induced by **this** link. Reading a claim
  does not prove it. For other models,
  [`Guarded.target_model_iff`](../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/Models/Linked.lean)
  applies to any Core comorphism at the claim's original carriers.
  The lexical reduct must realize the data and list operations and
  the local laws required by the chosen tree. `Guarded.qualified`
  and `Models.qualified` give the corresponding equations for
  qualified definitions in admitted models.

For a [shallow Lean client](lem-shallow.md#match-the-whole-source-and-reuse-a-lean-proof)
use `lem_files%` on named strings and `lem_standard%` for the chosen
target. `lem_certificate% d` and `lem_whole% d` use depth 64 by default.
`lem_public%` or `lem_qualified%` recovers a value at its lexical job.
`lem_native%` specializes it at the expected Lean type.
`lem_goal%` and `lem_matrix%` expose a named obligation and its
source matrix. Prove the Lean proposition, then use `source_iff` and
`lem_targets`. A [larger policy](lem-shallow.md#extend-a-checked-import-under-a-larger-policy)
can reuse a certified import at the matching boundary. These macros
check evidence for particular links. No macro adds a missing typing rule.

For a diagnostic run, `Whole.reportLinked d` continues after declines.
Filter with `fun row => !row.accepted`. The [report][whole-report]
contains the filename, zero-based file and job indices, the exact job
and its declaration or expression span. `report_jobs` preserves the
job list. `report_nodup` proves that each pair of file and job indices
occurs at most once, even when several components accept it.
`reportLinked_all` equates acceptance of every row with
success of `readLinked?`. Inactive slots and other declarations without
jobs remain in the file syntax. They do not contribute rows.
A compiled report measures only the input and reader settings used.

For a prepared build `b`, use `R := Whole.standardReader p`.
`R.files? b.files hr hd` checks existence without retaining all expression
trees. [`R.certificate b hr hd ok`][whole-checked] recovers the exact
readings given a proof that this compact check succeeded.
`R.readBuild? b hr hd` and `R.report b hr hd` work on incremental
suffixes. The equalities `hr` and `hd` identify the incoming rules and
carriers. Each callback receives these equalities in its **current**
world via the actual extensions. They are both `rfl` at the start.

#### Declaration contracts

[`Bundle.standard p`][whole-standard] packages the following partial
readers. The expression search defaults to 256 steps of depth. Class
and instance declarations use their own limit of 512. The
[mixed kernel tests][whole-standard-tests] cover both selections, a
reversed import, a false claim, exhaustion of the expression search,
an explicit foreign assignment and a later success after a decline.

| Selected installation | What the reader can certify |
| --- | --- |
| [Datatype groups][whole-dt] | Standard allocation and constructor publication outside `Num` and `Machine_word`, and groups with an inductive member even on those paths. Constructor laws follow the runtime through later extensions. |
| [Protected Num types](../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/NumTypes/Thms.lean) | Check the original nullary header, published type, local resolution and identity or batch transition. The law identifies the prepared carrier. A candidate must agree on this type operator. A primitive batch anywhere in a fresh-reference or pinned link suffices. Float carriers store bits. |
| [Word types and operations](../../../Silmaril/Logic/Lem/Library/Word/Installation/Thms.lean) | Check the configured opaque head or the saved wrapper and its incoming word slot. A Size wrapper also requires the exact dictionary and class note. Any admitted interpretation uses that slot. Identity at a type header leaves the candidate's carriers unchanged. |
| [Numeric families](../../../Silmaril/Logic/Lem/Numeric/Source/Whole/Thms.lean) | A pending header can specify an empty domain. A definition requires a populated domain, all permitted size assignments, the original operand, dictionaries where applicable and its runtime equation. |
| [Classes and instances](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Declarations/Standard.lean), [qualified values](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Install.lean) | Check the registration, selected dictionary, slots, written bodies and their incoming lexical scopes. Inactive method rows of a selected instance require typing but have no selected implementation. |
| [Pattern exports](../../../Silmaril/Logic/Lem/Pattern/Source/Whole/Read.lean) | One initializer, a checked total pattern and every saved projection at the [shared type parameters](lem-patterns.md#polymorphic-pattern-exports). |
| [Recursive values](../../../Silmaril/Logic/Lem/Recursion/Source/Written/Curried/Read.lean) | Check eligible curried jobs and [uniform unary list groups](lem-recursion.md#uniform-polymorphic-list-groups) at their shared type parameters. The law distinguishes ranked, ordered and interpreted bodies. A partial solution does not license unconditional total equations. |
| [Positive relations](../../../Silmaril/Logic/Lem/Indreln/Source/Coverage/Thms.lean) | Each rule premise followed by its head arguments in source order, the predicate and generated exports. Mapped callbacks use the separate extended policy. |
| [Directives and templates](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/Thms.lean) | Check the exact addition, replacement or unchanged frame, publication and operand terms. Interpret only supported tokens. Sorts and format slots retain presentation obligations. A separate format policy needs its own component. |
| [Pattern families](../../../Silmaril/Logic/Lem/Pattern/Source/Whole/Families/Thms.lean) | Check the registered empty and cons string patterns or empty and singleton set patterns, their preceding bindings and the identity transition. The byte cases are exhaustive. A larger set misses both patterns. The registration supplies no equation for the named eliminator. |
| [Library directives](../../../Silmaril/Logic/Lem/Directives/Linker/Whole/LibrarySites/Thms.lean) | Check supported machine-word type tokens against the prepared carriers. Module renames, warnings for unavailable operations and termination requests preserve the world. A request supplies no termination proof. |
| [External printers](lem-directives.md#selected-external-requests-in-whole) | After trying interpreted templates, recover supported imports, ordering constructors, external type and term requests, phantom word sizes and deferred inline operands. Evaluating a template needs a consistent interpretation at the requested types. Equating a call with source code also needs code comparison and realization. |
| [Field directives](../../../Silmaril/Logic/Lem/Directives/Linker/Field/Whole/Check.lean) | Check the selector and original operand. A quoted backend literal needs an explicit assignment to a preceding symbol at the required type. The directive does not redefine the selector. |
| [Collection specifications](../../../Silmaril/Logic/Lem/Library/Collections/Installation/Thms.lean) | Check the supplied operation, ordered class profile, exact wrapper and note. For an eligible missing operation the reader checks the unavailable publication and absence of an implementation. |
| [Number and string specifications](../../../Silmaril/Logic/Lem/Library/Numbers/Installation/Thms.lean) | Check a monomorphic catalogue header and saved wrapper against a unique incoming slot. Its reference value depends on that slot's interpretation. |
| [OCaml word injection](../../../Silmaril/Logic/Lem/Library/Word/Installation/Unavailable.lean) | Require the polymorphic word signature, its adjacent qualified OCaml token, vacancy, no competition and an identity transition. Both prover selections retain only the signature. No interpretation of the OCaml operation follows. |
| [Num_extra signatures](../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/NumExtra/Thms.lean) | On Isabelle, `naturalOfString`, `integerDiv_t`, `integerRem_t` and `integerRem_f` are type-only. The check requires vacancy, no later competing definition or printer and an identity transition. HOL4 uses the catalogue slots. |
| [Basic comparisons](../../../Silmaril/Logic/Lem/Library/Basic/Installation/Thms.lean) | With the compiled equations and standard data, structural equality is correct iff the incoming quantifier agrees on the equality probes, including at function types. `pairEqualBy` has only a signature on both selections. |
| [Pending class specifications](../../../Silmaril/Logic/Lem/Classes/Reconstruction/Whole/Specification.lean) | Check the original constraints, publication and metadata step. This reserves a scheme without assigning a value. A completed link discharges the reservation. |
| [Inactive siblings](../../../Silmaril/Logic/Lem/Elaboration/Unavailable/Inactive/Whole.lean) | Type the selected header, check the publication and the unselected sibling, and require a vacant key and an identity extension. In a separated build the unavailable name has no value or numeric family. |
| [List constructor](../../../Silmaril/Logic/Lem/Library/Lists/Installation/Thms.lean) | Check the original polymorphic `List.(::)` specification and a single fresh definition using exactly the incoming cons slot. |
| [Boolean definitions](../../../Silmaril/Logic/Lem/Library/Boolean/Installation/Thms.lean) | Check the original ordered truth table or the two lexical calls in xor and the exact saved definition. The export law uses the data basis. The xor source law uses the imported negation and equivalence. |
| [Scalar wrappers and unique description][whole-spec] | Check the imported scalar operation and saved template, or the selected `Function_extra.THE` specification, allocated `Maybe` layout and absence of a definition. The default description law fixes fresh primitives with `freshReference`. The example opts into the noncomputable mathematical profile. |

These checks leave gaps for other primitive tables, unavailable exports,
unsupported operand or binder forms and backend presentations. An
unavailable slot, a spelling match or a successful link alone supplies
no implementation law. A decline prevents this reader from certifying the entire candidate.
Another derivation may succeed.

To add an installation reader at the same policy, set
`B := (Whole.Bundle.standard p).union (Whole.Bundle.ofInstall extra)`.
Use `B.reader p` or `B.readDevelopment? p b`. For field quotations
the extra bundle is `Whole.Bundle.fields p assign`.
[`Contract.Law.union`][whole-union] requires **one** component to
authorize and justify the same plan and trees. The callback tries the
left component first. The erased proof gives no unique component
provenance when both apply. `ChainReady.union` preserves coverage of
an already certified prefix.

#### Containing policies

For a link with additional rules `r`, retain the inclusion
`inc : Component p.rules r p.types` and the hooks that built it.

```lean
let B := Whole.Bundle.component p inc fuel hooks
let R := B.readerWith p inc fuel hooks
R.readBuild? b rfl rfl
```

The component checks the protected Num and word headers, Basic comparisons,
pending and inactive headers, catalogue, list and collection specifications,
scalar wrappers, classes, instances, qualified
and Boolean definitions, pattern projections, library directives and
templates, including plain bindings of ASCII aliases. Class operands use
the supplied hooks in their preceding worlds. A different publication,
body or transition can cause a decline even if the larger policy
reuses the same symbols. To add an installer at `r`, use
`B.union (Whole.Bundle.ofInstall extra)`. The expression reader
checks each proposed operand against the issued Core term.

[`B.withAllocations p back`][whole-supplement] adds datatype groups
outside `Num` and `Machine_word`, groups with an inductive member
on either path, and size-indexed numeric jobs.
`back : Supplement.PreservesAllocations p.rules r` restricts both
kinds of declaration authorization to Standard **only** on type groups
and numeric publications. Forward inclusion alone cannot do this.
For guarded list unfolding use `Supplement.unfoldr p.rules`.
For guarded unfolding over the HOL4 ordered-collection alternative use
`(Supplement.ordered p arb).trans (Supplement.unfoldr _)`.
The [kernel test][whole-supplement-tests] compares the two reports on
the same link. The backward law leaves the ordered function `arb`
unconstrained. Checking a recursive operand still requires the
[recursive installer](../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Read.lean).
[Its input reader](../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Inputs/Read.lean)
uses `Governed r` for the actual policy and `Development.pinned`
for primitive batches. It can decline steps for which only the
syntactic checks succeed.

Collection wrappers must use the slot in the specified component.
For the HOL4 ordered alternative add
`B.union (Library.Collections.Installation.ordered p arb orderedInc)`.
Here `orderedInc` includes the **ordered** policy in the actual one.
The base component alone cannot identify this copy of the input.
The [collection tests](../../../Silmaril/Logic/Lem/Library/Collections/Installation/Tests.lean)
distinguish two operations of identical scheme and check dictionary order.

For unique description use `B.withDescription p desc` with
[`desc : Standard.Denotation.Whole.PreservesDescription p.rules r`][whole-input].
This law delegates the selected publication of `Function_extra.THE`
to Standard. Its reader fixes the fresh primitive with `freshReference`.
The [test][whole-standard-tests] reads the same two jobs with only
allocation inversion and then with this extra check.

`PreservesHeaders` also covers all specifications and plain bindings.
`B.withHeaders p back` uses both `back.allocations` and `back.description`.
[`Bundle.nominal p want`, `Bundle.mapped p level` and
`Bundle.mappedNominal p level want`][whole-supplement] add direct or
mapped relations, ordinary recursive sites and, where selected, original
nominal recursive bodies. Each ordinary recursive check uses
[`Local.Selector`](../../../Silmaril/Logic/Lem/Recursion/Unfold/Written/Local/Defs.lean)
on the actual frames and publication. At a written nominal group,
nonempty scheme keys disable that fallback. A union needs local
inversion for **both** policies to use the ordinary reader.
They also establish the [field premise law](../../../Silmaril/Logic/Lem/Directives/Linker/Field/Whole/Supplement.lean)
for their precise rule order. For a different policy, `Bundle.fieldsWith p own assign`
needs this law and any backend assignment. Give `readerWith` the
corresponding component and hooks. A residual without the written
recursive RHS is insufficient.

The [mixed test][whole-supplement-tests] reads every job of a record,
class and instance, a qualified tuple argument, a termination request
and a field directive under Standard and the mapped/nominal rules.
The HOL-only definition is absent in the Isabelle selection.
`together` checks a single history with nominal mutual and ordinary
list recursion. `residual_only` shows the decline when the nominal
bodies were skipped. [LibraryTests](../../../Silmaril/Logic/Lem/Reconstruction/Whole/Supplement/LibraryTests.lean)
checks protected headers and the original size printer alongside a
recursive import client. For kernel reduction of the printer cursor
check, use `import all Silmaril.Logic.Lem.Surface.Parser.Certificate.Equality`.
For separate collector, predicate or traversal policies,
[`Recursion.Nominal.Single.bundle`](../../../Silmaril/Logic/Lem/Recursion/Nominal/Single/Read.lean)
takes the matching reader with the inclusion of **its** fold primitive.
The [binary tree reader](../../../Silmaril/Logic/Lem/Recursion/Nominal/Binary/Written/Read.lean)
also requires the class component used to select the methods.

For opt-in refutable patterns and do actions use
[`Pattern.Source.Completion.Scoped.reader`](../../../Silmaril/Logic/Lem/Pattern/Source/Completion/Whole.lean)
with `B.install`, the root filename, grants and the required point
symbol. This extends the expression search within that source and
leaves the installation checks unchanged. Completing a miss in HOL
gives no OCaml evaluation law at that input.

#### Varying primitive inputs

`u.justified checks` uses the [installation input laws][whole-input]
with a supplied meaning and policy. For **every** installation matched
by the alignment, `checks` must prove the meaning on every restored
primitive assignment allowed by that policy. `booleanInputs` in the
[kernel tests][whole-standard-tests] discharges this condition for
a Boolean link under any policy. `Meaning.union` requires **each**
authorizing component's meaning for the same plan and trees. The
syntactic union alone cannot discharge both laws on an overlap.
For checks confined to a single tree, use `Standard.Denotation.Whole.matched`
with a proof that it matches `withInputLaw A meaning policy`.
`site_iff` further restricts the required inputs to the ones admitted
after the prefix that can extend through the remaining suffix.

`Justified.target` then applies to a target model solving the entire
history whose reduct has permitted inputs. A source clause still
requires its local interpretation laws. `Justified.joint` gives joint
existence under model expansiveness, a bijective source reduct and
an admitted initial model. Uniqueness there concerns the input table.
Finite compiler replays do not establish these hypotheses.

For example, the [list import test](../../../Silmaril/Logic/Lem/Library/Lists/Installation/Tests.lean)
reads the [original signature and ASCII alias](https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/library/list.lem#L34-L36)
and a client of `List.cons` on both selections. `Binding.bijective`
gives unique expansion across this single definition for every incoming
model. For a scheduled binding and a target model solving the compiled
history, `target_iff` identifies exactly when the export is Lean's
`List.cons` at every pointed type. The incoming cons slot must have
that interpretation in the lexical reduct. The other list slots can
vary. `designated` discharges the cons condition in a linked runtime
with active rules.

[The two-file example][whole-ex] checks both Standard selections. One
nested datatype installs a fresh primitive batch, two ordinary definitions
are used, and the two claims have respectively zero and one type and
local parameters. The declaration tree retains an inactive OCaml binding.
The [tests][whole-tests] prove that omitting the installation contract
makes the same batch untypable, even though the type group has no RHS.

Each installation operand has a nonempty family of contexts.
`Family.sized` covers all assignments satisfying the supplied predicate.
The contract must justify that predicate and the contexts from the
declaration. A supplied form must account for its own children and
meaning. Arbitrary profiles need not do so. An inactive body can be skipped by a single selection.
See [private typing](lem-cross-target.md#unused-ocaml-only-names) for
additional checks in both preceding worlds without installing the body. A selected instance still includes all its written method
bodies, even if some require type-only evidence. Absent layout derivations and
jobs without a typing derivation admit no certificate for that candidate. No general
translation of all adapters or proof of checker completeness follows.

[whole-standard]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Standard.lean
[whole-spec]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/Read.lean
[whole-input]: ../../../Silmaril/Logic/Lem/Standard/Denotation/Whole/Thms.lean
[whole-standard-tests]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/StandardTests.lean
[whole-readings]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Readings.lean
[whole-checked]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Checked.lean
[whole-guarded]: ../../../Silmaril/Logic/Lem/Reconstruction/Expression/Read/Combined/GuardedTargets.lean
[whole-report]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Report/Thms.lean
[whole-union]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Union.lean
[whole-supplement]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Supplement/Thms.lean
[whole-supplement-tests]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Supplement/Tests.lean
[whole]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Thms.lean
[whole-def]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Defs.lean
[whole-syntax]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Syntax.lean
[whole-match]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Matching.lean
[whole-read]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Read.lean
[whole-meaning]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Meaning.lean
[whole-dt]: ../../../Silmaril/Logic/Lem/Datatype/Source/Whole/Standard.lean
[whole-ex]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Examples.lean
[whole-tests]: ../../../Silmaril/Logic/Lem/Reconstruction/Whole/Tests.lean

### Scheduling and reordering files

[`validateAgainst_iff`][schedule] characterizes a closed batch by valid,
distinct module names fresh over the registry and supplied import roots.
`schedule_iff` adds exactly the absence of a nonempty dependency cycle.
`Schedule.build` needs one unit of file fuel per input. It gives the
prescribed order, an error checking a file after a typed prefix or a
runtime collision with an unavailable signature after the complete chain.
[Standard][schedule-std] has the same guarantee after successful carrier
preparation with valid built-ins on a supported target.

`Standard.linkFiles_eq_of_schedule` gives identical builds up to the input
index when the schedule agrees. `Standard.layouts_eq_of_schedule` covers
the lexical witness proposals on that same schedule. The machine
width is invariant under permutation with distinct names. Independent
siblings can still supply conflicting instances to a common client.
[The example][schedule-example] returns opposite answers when the siblings
change places.

Standard follows the [pinned driver's][deps] priority on supplied files.
If the head is blocked, [`pick`][priority] brings its least missing
module name to the front and retries. The promoted file's dependencies
come first. `pull_complete` bounds the number of visits by the head's
one-based position in any legal order. Supplying a legal order preserves
it. `pickReady` exposes the earlier first-ready policy.

Matching the schedule leaves a separate backend difference. In the
example, let the client import only `Left`, with `Right` still in the
batch. Standard uses [all preceding factories][factory]. If `Right`
comes between `Left` and the client, the call returns `false`. If
`Right` comes after the client, the installed answer is `true`.
The pinned compiler [transforms using the final environment][final]
and emits `false` in both orders. Use [instance coherence](lem-instance-coherence.md)
to check re-selection at a particular use. For all clients of a given
reference list, `contexts_iff` requires preservation of the supplied
values. Identical dictionaries are sufficient but can be unnecessary.

An [unimported prefix][isolate] leaves the client's initial scope and
executable layout unchanged. With common prepared carriers, policy and
imports, [`Standard.linkAfter_jobs_perm`][iso-standard] permits different
schedules. Both continuations must succeed and none of the new files
may request another by its full file name. All jobs, including the scopes
of polymorphic obligations, agree up to permutation.

`linkAfter_run_eq` compares a concrete claim found under both orders.
It needs a unique job at the key, resolution and rigid checking against
the common imports, and ordinary resolution of both actual lowerings.
`claim_term` identifies the renaming of symbols into each world.

For claims that call **new definitions**, select their dependencies in
order. [`Shared`][chain-def] extends the imports by fresh ordinary
definition jobs. Each body must resolve and rigidly check using only the
chain so far. Both builds must record the same scheme. With adapters,
the original saved body must resolve in its recorded scope.
[`shared_models`][chain] uses the presented equations to give maps into
both final worlds. They commute with the import maps. Any two admitted
models agree on the chain exactly when they agree on the imports.

[`Standard.linkAfter_shared_run_eq` and `linkAfter_value_heq`][iso-standard]
compare a concrete claim and entire polymorphic value functions. Claim
lookup still needs uniqueness, rigid checking in the chain and ordinary
resolution of the actual terms. The two public values must identify the
same symbol in the chain. [`sameClaim?` and `sameValue?`][chain-check]
return proofs without evaluating either side. Supply canonical keys
and a resolution budget. Failure, including an opaque symbol comparison,
is inconclusive. [The clients][iso-test] call a new polymorphic identity
through two further definitions. Switching the target changes the answer.
This result leaves independent carrier preparation, adapter installations
and changing dictionaries open.

### Which names a module exposes

[The module theorems][scope-thms] apply to any planner and target.
`Action.modules_iff` and `ModuleGroup.action_checked` resolve a whole
group in the **original** scope before applying any changes. In the
[reference checker][scope-check], each [union][scope-union] prefers the
incoming binding. `Namespace.overlay_values` and `overlay_modules`
therefore search from right to left and fall back to the previous
table. `overlay_typeSlots` selects a class reservation, nominal head
and type binding together. `overlay_types` projects this choice to
the two type lookups. A class alone hides both older entries.
`overlay_types_of_unreserved` recovers the two-way shadowing rule
when the incoming spelling has no class reservation.

| Source action | Opens names locally | Re-exports names | Records a resolved import |
|---|---|---|---|
| `import` | No | No | Yes |
| `open` | Yes | No | No |
| `open import` | Yes | No | Yes |
| `include` | Yes | Yes | No |
| `include import` | Yes | Yes | Yes |

`Scope.useModules_effects` gives all five cases. An alias publishes the
same module table and canonical identity. A [nested block][scope-ctxt]
inherits visibility, starts with empty exports and returns only its
exports under the child name. Claim labels remain file-wide.
`Layout.local_modules` identifies the duplicate-check list in reverse
declaration order. Without an include in that block, only its immediate
aliases and module definitions add exported module names. A later
include can shadow an earlier binding. `Scope.leave_resolves_iff`
requires that no value blocks the module prefix.

The [driver][scope-driver] distinguishes the [written imports][scope-ast]
used to select files from the [resolved paths][scope-resolved] passed
to clients. `fileScope_lookup` and `mem_accessible_iff` identify the
visible roots and transitive requirements. For example, `import A.N`
schedules `A` but needs a way to see `A`, such as a separate `import A`.
An alias named `A` can redirect the import. `TypedFile.requests_length`
counts exactly the top-level source requests, including duplicates.
Imports inside children add no requests to the parent.

`Files.keep_resolution` and `Build.append_value` apply to the **public
registry** across fresh file extensions. Given a successful continuation
and an old value, [`Development.standard_value`][scope-continue]
guarantees a new lookup at the same path and scheme with the same key
and denotation. The next file's private scope still depends on its imports.

[The replay][scope-replay] compares assertion values, rejections,
dependency order and the [last-component diagnostic][scope-lookup].
The alias target and child layout are checked before duplicate names.
The five-file `-ident` example uses different types for competing
bindings. Some grouped opens with shadowing typecheck upstream but
yield unbound names in its generated OCaml. The proofs concern source
lookup. External code generation, exact diagnostic wording and the
order of errors across distinct checking passes remain outside them.

#### Public names across different elaborations

[`Lexical.Block`][lexical] gives a meaning to the original nested
declarations before their bodies are lowered. It resolves source
modules with `ModuleGroup` and `ContainsModule`. Its outputs are
public overlays in source order and resolved requests in linker order.
A local policy supplies only spelling–key pairs. `Ordinary` derives
these from `val` and plain binding heads. This judgment alone checks
neither the bodies nor freshness, target selection or pending promises.

The [projection and agreement theorems][lexical-thms] apply as follows.

* `Layout.lexical` bounds the local choices by `Offered`. It uses
  active ordinary bindings, the actual install jobs and possible
  inactive reservations. `Trace.lexical` restricts those reservations
  to recorded pre-action scopes. `Scope.install_lexical` accounts for
  pending and type-only spellings, families and aliases.
* `Projects.export_lookup` searches only the public contributions,
  latest first, then the previous exports. `checkPrivate` suffices
  when no immediate include or possible local binding supplies the
  spelling. It checks the original block and same-path installation
  jobs. `TypedFile.private_after` excludes the direct qualified value
  in every checked continuation. A child or alias can still deliberately
  re-export the value at another path. A failed check leaves privacy open.
* `Block.transport` needs agreement only at inherited module roots
  used by source module actions or aliases anywhere in the block.
  `Projects.agree` also needs the same initial path, lexical exports
  and requests, and equal local contributions at each occurrence.
  `ordinaryAt_of` and `OrdinaryAt.agree` discharge the latter when
  every adaptable occurrence is active and there are no installations.
  The general criterion allows different jobs. It compares all offers,
  so a policy admitting several spellings can fail it.
* `TypedFile.lexical_agree` compares two derivations of the same file.
  Registries, schedules and targets can differ. At the relevant roots
  require equal accessibility and, when accessible, equal lexical
  module tables. Require agreement of local offers. The resulting
  exported tables and requests agree. `TypedFile.lexical_resolves_iff`
  carries qualified lookup through any subsequent file chain.

`Namespace.lexical` retains identities and ordered value and module
tables recursively. It preserves and reflects `Resolves`, including
shadowing. It erases type slots, fields, constructor tags and signatures.
The results imply neither equal restrictions or dictionaries nor equal
values or success of another elaboration. The [tests][lexical-tests]
prove privacy under changed private bindings, exhibit two distinct
legal layout publications and link a named client with a hidden
sibling in two orders. Both targets use the same keys and return
opposite Boolean values.

### Where uniqueness holds

[Resolution.Thms][resolution] proves complete module and value lookup for
the declarative namespace rules. `Resolved.local_iff` selects the nearest
matching binder. A local root blocks global qualification. For
[record projections][prefix] the shortest value prefix wins, as in the
[pinned checker][dot]. `Resolved.unique` fixes the entire implicit tree,
including under nested lambdas and local lets. These results also apply
in adapted worlds and in the [class resolver's view][view].

`Principal.resolved_instance_iff` gives a unique typed reconstruction
at precisely the instances of a principal scheme. Given a resolution
and **no adapter rules**, `Resolved.check_iff_unique_lowering` says
checking at a fixed type succeeds exactly for the unique declarative
lowering. [`(fun x -> true) []`][hidden] resolves uniquely but admits both
Boolean and natural element types at the same result type. The checker
rejects it. For adapted nodes establish which rule applies and how it
interprets each child.

A public value witness resolves a path and identifies a symbol. For
every Standard link the shallow lookup recovers that very witness.

```lean
module
import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Resolution.Thms

open Silmaril.Logic.Lem

example {target files path s} (d : Standard.Linked target files)
    (v : Shallow.Value d.development path s) :
    Shallow.value? d.development path s = some v :=
  v.find
```

### Overloaded calls can lose source tuple arity (§§7.15–16, 9)

[`TypeIn.tuple_iff` and `Resolved.tuple_iff`][tuples] show that a flat
tuple and its right-nested pairs can give the same Core type and implicit
tree. The [Lem matcher][match] checks source tuple length.
[`Reports.previous`][reports] rules out cross-arity override warnings
at registration. [`Selected.unique`][class] fixes the dictionary evidence
for a given **Core** goal and ordered table. Neither result establishes
which instance a source call should use.

```lem
class (Tag 'a) val tag : 'a -> bool end
instance forall 'a 'b. (Tag ('a * 'b)) let tag x = false end
instance forall 'a 'b 'c. (Tag ('a * 'b * 'c)) let tag x = true end
let flat = tag (true, true, true)
let nested = tag (true, (true, true))
```

The pinned compiler gives `true` for `flat` and `false` for `nested`.
Bare Core search can give `true` for both. With only the pair instance
it can find a dictionary even for `flat`. The same ambiguity occurs in
[prerequisites][prereqs] of a unique outer list instance.

The [file adapter](lem-classes.md#standard-file-linker) reads direct
operand shapes and rejects ambiguous erased calls. [`matching_arity`
and `Choice.unique`][grouping] cover shape-indexed search and restoration
of the original factories throughout the evidence tree. [Source scheme
keys][shape] keep grouping for scoped bindings. [`Shape.Fits.determined`][fits]
gives uniqueness when solving a grouped call fixes every type argument.
The [source shape judgment](lem-classes.md#grouping-on-original-typed-expressions)
retains these keys on the original typed expressions. Annotation keys
are unique at a given carrier, including through aliases. For ordinary
trees with variable binders disjoint from constructor names, full
shape typing implies the reader's grouping judgment. A rigid operand
determines at most one restored choice. A tuple factory must match the
written arity. Equal **typed terms** can still require different keys,
and ungrouped source typing admits conflicting conditionals.
The [scoped definition reader](lem-classes.md#reading-a-saved-definition-with-scoped-keys)
checks the tree of the actual translation against these constraints,
including ordered class operands under a let or a lambda. Its test
recovers opposite factory choices at the same carrier and rejects a
forged key on an unused initializer. It returns a certificate of
source typing, lowering and denotation when successful.
A [monomorphic receiver](lem-classes.md#propagating-a-receiver-domain-into-a-callback)
can supply a grouped domain to a bare lambda containing an
overloaded call. The scoped installation reader certifies such
inferred definitions in the original factory environment.
A [later operand](lem-patterns.md#inferring-tuple-grouping-from-a-later-operand)
of a polymorphic call can determine a local function's domain.
For a [signed quantifier or comprehension](lem-sugar.md#captured-tuple-types-in-signed-queries),
an optional reader recovers groupings captured from that job's scope.
Completeness of key inference, shape rules for other extension forms
and general agreement with pinned search remain open.

### Nested type arguments (§7.7)

For `nest (nest 'a)`, the [independent unary formation check and model](lem-datatypes.md#iterated-applications-of-the-same-unary-type)
retain the full application depth of each constructor field. They
supply induction, a unique fold and a pointed type interpretation at
every assignment. Since the [baseline][baseline], Standard has gained
[scoped allocation](lem-datatypes.md#scoped-standard-allocation)
for pure iteration of the same unary head. It publishes the constructors
and checks the [annotated client](../../../Silmaril/Logic/Lem/Datatype/Nested/Link/Standard.lean)
and both assertion outcomes with the default whole-file reader. With a
realizing model for one preallocated family, [`declaredIn`](../../../Silmaril/Logic/Lem/Datatype/Nested/Link/Thms.lean)
preserves the exact constructor equations after linking.
`Matching.withPatterns` adds strict matches. The [whole-file example](../../../Silmaril/Logic/Lem/Datatype/Nested/Link/Example.lean)
proves one original claim true and the other false. Both induced target
signatures entail the first translation and do not entail the second.
The datatype guide reports a different result for pinned output.
Isabelle2026 rejects the declaration and HOL4 loses one nested
application in the constructor type.

### Variable names on nominal types (§7.7)

The [pinned checker][name-test] normalizes the type head of a variable
in an expression or pattern and matches its name at offset zero.
With `type t [name = "x"] = | X`, it accepts `xyz : t` but rejects
`y : t` even when unused or typed through an alias. A binder of
type `list t` has a different head. A top-level constant can have type
`t` and a different name.

[`Standard.Linked.supportedSection`][names] covers all type occurrences,
including nested modules. [`rule?_iff`][binders] characterizes the
[grammar][rules]. An identifier prefix may stand alone or end in `.*`,
`$` or one bracket class. A class admits identifier characters, spaces
and ascending ranges, with optional initial `^`, final `?`, `*` or `+`
and end anchor `$`. `CharClass.matches_iff` gives the prefix and length
conditions. An unanchored final `*` can repeat the last character zero
times. `.+suffix$` requires a nonempty prefix. Escaped Str alternation
joins branches. This covers both restrictions in [the pinned datatype
replay](lem-datatypes.md). Abbreviations cannot introduce restrictions.

[`registered`, `imported` and `file_checked`][binders] connect canonical
keys, visible file interfaces and the actual checked code.
[`Standard.Linked.client_checked`][names] combines them for a new client. For a
nontrivial local or imported rule, [`Sites`][sites] aligns source
parameters and uses with Core lambda domains and variable indices.
`validate_iff` characterizes success for some traversal budget.
`Safe.every` covers every aligned site. `CodeOK.definition` identifies
the symbol's implementation at all type assignments. `CodeOK.claim`
covers the renamed term. [`hidden_nameRules`][isolate] excludes
unrelated files even on continuation.

A bare name can denote either a variable or a constructor. For
`type box = | Box of t`, the argument of `Box Box` is a binder named
`Box`. The [file pass][sites] uses the canonical constructor declaration
and the incoming locals. Only an unshadowed nullary constructor can
suppress a bare binder. `Safe.global_iff` distinguishes a constant
from a local and `Safe.typed_iff` exposes the expression inside a type
ascription. A pattern annotation is checked against the input type by
the pattern resolver. Neither kind of annotation exempts variables
from the rule. `Safe.letIn` for an ordinary local definition requires
that the head does not resolve to a constructor.

For compiled matches and local pattern bindings,
[`compiled_iff`][match-names] recovers the checks on the scrutinee and
all abstracted rows given equal binder counts. `input_rows` and
`parameter_rows` recover the allowed names at their actual types,
including when a multi-argument lambda or `function` shifts the row
bodies past the unnamed packed input. They require equal lexical
and typed names in scope order. Neither reachability nor the choice
of completion matters.

A guarded let such as `let [xyz] = [X] in true` can apply the selectors
directly. A separate [hit proof](lem-patterns.md) justifies this lowering.
`direct_binders` recovers the input check and the names at their actual
types from `Safe` on this code, given lexical agreement and a patterned
head. It also handles `let B xyz = B X in true` for a visible constructor
`B`. [`input_iff`][binders] characterizes the scrutinee check by
`InputNames`. The source rules visit each record field and update base,
each aggregate element and both branches of a conditional even if the
pattern discards them. An initializer containing a nested let, lambda
or match is outside these rules.

For a file-level declaration such as `let ((xyz : t), flag) = (X, true)`,
[`CodeOK.pattern`][published-names] uses the original installation job
and retains the check through any later extension. Given that job and
the governing policy, `PatternOK.installed` recovers the typed pattern,
the justified initializer, totality, and one simultaneous match for all
published symbols at each type assignment. The name of every typed
occurrence is allowed. The proof reads the monomorphic types from the
canonical exports, so no agreement of lexical traversals is required.
This optional pass rejects polymorphic pattern exports.
The [kernel example][typed-name-tests] checks the imported rule, the
publication and a client's Boolean result.

This file rule requires `bindingRhs b = none`. Write `let (Box xyz) = Box X`
when a restriction is visible. The pin accepts the spelling without
parentheses, which the file pass reserves for named jobs. On the
file-level record example in the [tests][name-tests], the pin accepts
the source under `-lem` but both target printers report an unsupported
record pattern. Neither printer error establishes a target equation.

[`Pattern.Source.Form.named_of_safe`][typed-names] applies to all four
direct forms. It requires `Safe` on the emitted term and the executable
lexical comparison `Form.agrees`. For a mixed source reader, wrap the
pattern proposer with [`Pattern.Source.withNames rs`][reader-names].
It checks the actual typed scopes and retains strict coverage, without
a namespace agreement hypothesis. `Arms.named_iff` covers every typed
occurrence, even in unreachable arms. `Arms.named_bindings` gives the
name, static type and unique value of each new slot on the first hit.
[An imported example][typed-name-tests] changes only the rule to refute
admission of the same checked function. This condition concerns new
pattern binders. It imposes no laws on unrelated extension forms.

There is a deliberate stricter case. With the restriction above, the
pin accepts `val f : t -> bool let f (_ as y) = true`. Its check visits
`P_var` and expression `Var`. Using `y` in the body fails. Here every
alias introduces a checked slot even when unused. Run the pin on the
consumer as an output root to exercise its spelling check.

The [pinned pass][name-pass] traverses [typed alternatives][name-walk]
before target filtering. [`file_inactive`][binders] locates excluded
definitions and claims even inside modules. [`Inspects`][inactive-names]
threads signatures in source order at canonical keys. The check uses the
preceding lexical scope and the **completed file world**. It installs
no excluded symbol or obligation. It does not unify the independently
inferred runtime schemes of different target selections.
[Tests][name-tests] exercise both orders and imports. With a nontrivial
rule in scope, unaligned lowerings, installer-owned values outside
these pattern and [numeric family][numeric-names] rules, and inactive
destructuring, recursive, inline or relation declarations fail explicitly. General
OCaml Str syntax and agreement of inferred types remain open.

## Obligations by construct

Read each row with the source policy, lexical scope and type assignment
fixed. [Standard.Thms][standard] supplies ownership proofs for specific
jobs. Adding a rule to a union does not establish that competing rules
give the same result.

| Manual | Evidence and scope | Boundary |
| --- | --- | --- |
| §§7.3, 7.8, 7.15–16, 9 · Polymorphism | [`generalize_principal`][infer] handles the implicit rank-one fragment. [`resolve_iff`][class] uses a fixed ordered table and non-exhausted search. [Class installations](lem-class-declarations.md) justify the written methods on admitted primitive inputs. | Keep grouping and ordered dictionary arguments. [Re-selection](lem-instance-coherence.md) and equality with mathematical equality require their own proofs. An unconstrained dictionary parameter need not obey any class law. |
| §§7.3, 7.8 · Lengths | [`Solver.sound`][size] proves entailment of checked ranges. [`AtUse.denotes` and `Applies.denotes`][mixed] justify qualified calls. [Canonical vector translation](lem-numeric.md#equations-and-assertions-on-unrestricted-target-inputs) normalizes higher-order inputs. | [Dictionary search](lem-numeric.md#dictionaries-in-symbolic-bodies) restricts nested varying sizes and defaults with prerequisites. A fixed specialization leaves the claim over all lengths open. |
| §§6.3, 7.7 · Types and records | [Indexed groups](lem-datatypes.md#changing-parameters-in-a-recursive-group) allow different arities and changing arguments. They have constructor, induction and fold laws, including [labeled unary wrappers](lem-datatypes.md#labeled-recursive-positions-and-native-admission) under products and lists and [function results](lem-datatypes.md#positive-function-results) over closed Boolean products. [Record laws](lem-datatypes.md#record-laws-for-standard-clients) cover construction, projection and updates. [`ExposesFamily.after`][data] transports equations. | Supply points and compatible carriers. Check native datatype admission separately. Distinguish recursive positions from independent fields, which may already contain functions. |
| §§7.2, 7.4–5 · Patterns and expressions | [`compile_iff`][pat] identifies the first matching row under the observation laws. [`admitWith_iff`][finite-matrix] covers finite matrices. [`first_binds`][occurrences] identifies binder occurrences. [Offset patterns][offset], [vectors](lem-numeric.md#total-vector-patterns), [strings](lem-strings.md) and [numbers](lem-numbers.md) have specialized laws. | A hit is independent of the miss value. Check bounds, pattern coverage, designated literal operations and selector equations. Some views lack finite coverage tests. |
| §7.5 · Collections, quantifiers and do blocks | [`Step.meaning`][sugar] and [open child interpretations](lem-sugar.md) cover sets, restricted binders, comprehensions and monadic continuations. | Retain list order and multiplicity, bind at the actual module, and justify refutable actions on the values observed by bind. Finite enumeration needs coverage of the domain. Logical quantification can be noncomputable. |
| §§6.2.4–5, 7.14 · Recursion | [`Group.mem_denote_iff`][partial] equates the least graph with success at finite depth. [Simultaneous bodies](lem-recursion.md#original-bodies-of-simultaneous-groups), [nominal recursion](lem-datatypes.md#recursive-functions-over-a-linked-datatype) and [traversals](lem-recursion.md#recursive-predicates-under-a-linked-traversal) have source equations. | [`recursive_expansion`][rec] needs totality at every assignment. [`totalSolutions_image`][tot] characterizes the surviving imports. The [automatic setting][termination] only requests a proof attempt. |
| §7.6 · Inductive relations | [`Block.derives_iff`][rel] equates least membership with derivability. [`runWith_iff`][search] covers complete search plans on success. [Logical predicates](lem-indreln.md#logical-predicates-and-witness-checkers) can avoid search. [Mapped groups](lem-indreln.md#varying-the-inputs-of-a-mapped-group) have a unique assignment at fixed carriers and codecs under traversal and primitive laws. | For more general [typed open clauses](lem-positive-relations.md), identify the original operands and prove monotonicity of the entire consequence operator, including head arguments, at every type assignment. A mapped callback needs its traversal law. Equal predicates can admit different witnesses. [Auxiliary generation](lem-indreln.md#witnesses-and-functions) restricts the group to monomorphic schemes. A timeout gives no refutation. |
| §§5, 6.2, 6.5, 7.9, 7.13–14, 8–10 · Targets | [`Linked.replacement` and `Linked.printer`][standard] distinguish equations and foreign sites. [Typed expansion][inline] requires agreement. [Refactoring checks](lem-directives.md#checking-refactored-lem-source) re-link edited sources and can detect capture. | A changed name, layout, implementation or selection needs the corresponding comparison. See the declaration rules below. |

### Declaration inventory

The [constructor check][decl-inventory] covers the seven raw types
in this inventory. Compare the [pinned declarations and representation syntax][ast-decls].
All 12 top-level alternatives are represented. Lem's single target
representation declaration splits into `termRep` and `typeRep`.
The check detects a changed constructor list. It does not certify all
combinations of arguments or equivalence with the pinned checker.

| Raw forms | Typing and meaning | Limits |
| --- | --- | --- |
| `modules` (five actions above), `moduleAlias`, `moduleDef` | [Job-free scope and export rules][lexical-thms]. | [Layout][layout] also enforces local freshness and discharges promises. |
| `spec`, `value` (plain, inline, transform, recursive) | [Signatures and jobs][elab], [typed replacements][inline], [admitted recursion][rec]. | A promise or unavailable signature supplies no body. A [target-restricted transform][pin-methods] has no `Action`, even inactive. |
| `types` (opaque, abbreviation, record, variant) | [Checked groups and member equations][data]. | Opaque carriers need interpretation. Recursive positions and size profiles need their own admission. |
| `classDef`, `instanceDef`, `relations` | [Method schemes and dictionaries](lem-classes.md), [least relations and witnesses][rel]. | The [pin][pin-methods] restricts instance bodies. A selected instance may omit implementations on a target while retaining type-only evidence for inactive rows. |
| `claim` (lemma, theorem, assertion) | [Typed obligations][code] for the selected targets. | Typing supplies no proof of truth. |
| `backendModules`, `directive` | Backend module strings are foreign requests. Directive cases follow below. | Source visibility and evidence of an external interpretation are separate. |
| `compileMessage`, `renameModule`, `rename`, `termination`, `flag`, `asciiRep` | [Presentation settings](lem-directives.md). Unrestricted ASCII can also publish a source spelling. The [pin][pin-flag] prints a diagnostic for a flag and leaves the context unchanged. | A setting proves no termination or representation law. Field and value namespaces are distinct. |
| `termRep` (replacement, operator, special, undefined), `typeRep` | [Templates and carrier substitutions](lem-directives.md), [field declarations](lem-field-directives.md), [foreign sites][external-meaning]. | Replacing a live symbol requires agreement with its body. A typed field RHS does not redefine the selector. An empty slot supplies no equation. See §8.2 [above](#where-the-source-rules-stop) for fresh implementations. |
| `sorts`, special formats | [`External.Sites.audit`](lem-directives.md#special-function-formats-and-backend-sorts) checks the positions and ordered hole expressions. | Supply sort membership, carrier agreement and a capture-free interpretation of the format at each admitted instance. |
| `patternMatch` | [`Family.checkSite` and `Family.Whole`](lem-pattern-families.md) cover selected ordinary rank-one families. The header names preceding symbols and has no expression operands. | Prove constructor separation, promised coverage, eliminator equations and the default on misses. Restrict instances if a sort law is conditional. Length formals, hidden dictionaries and priority among competing families are outside this check. |

## Which models and which proofs?

The [graph registrations](../../../Silmaril/LogicGraph/Consequence/Lem/Development/Defs.lean)
start at `logic.lem.development`. Its `to_hol`, `to_hol4` and
`to_isabelle` comorphisms have model expansion. The corridor from
`logic.lem.core.room` restricts models by the development contract.
Restricting models can add consequences. The graph contains a
counterexample to reflection back to bare Core.

For a checked build `b`, use [`Development.Target.compileHOL b`,
`compileHOL4 b` or `compileIsabelle b`](lem-link-equations.md).
The ordered rows contain ordinary defining equations and selected
claim instances or schemas. Each keeps its binding. `holds_shallow_iff`
reads the internal HOL sequent in Lean. `solves_iff` reconstructs the
definitions from the starting symbols, carriers and fresh primitives.
`admitted_iff` also checks the policy at each intermediate reduct.
`entails_iff` compares consequence over those models.
`goal_source_iff` and `definition_source_iff` need the original tree
and its form and primitive laws there. This works for all pointed type
assignments and local environments. Size-indexed values specialize
separately. A finite output list does not bind all natural sizes.

In an [interleaved file](lem-shallow.md#interleaved-claims-in-a-complete-source-batch),
`Goal.sentences` maps each size instance along the actual suffix.
For an unrestricted family, [`Goal.family_target_iff`](logic-hol4.md#lexical-claims-and-definitions-at-arbitrary-lengths)
equates satisfaction of the whole set in one target model with truth
of the original matrix at every size in its lexical reduct. It needs
the prepared carriers, standard data and vectors, and preservation of
numeral payloads and projections used by the matrix. For a size-indexed
definition, `Definition.equations_iff` characterizes the additional
equations by the source function on all admitted inputs. The expanded
runtime satisfies them simultaneously. Imported functions and
dictionaries in other models must be interpreted at the actual sites.

For one signature across rows, see [HOL and Isabelle/HOL source
readings](lem-isabelle.md#read-the-original-source-in-both-rooms) and
[HOL4 shared histories](logic-hol4.md#one-hol4-signature-for-a-checked-history).
Keep the distinction between an induced family of models and one
independently interpreted native signature. [Joint ground batches](lem-emitted.md#joint-models-and-signature-reducts)
need compatible carriers and agreement where qualified instances coincide.
For [separate selections](lem-isabelle.md#compare-separately-selected-histories),
`Joint.entails` needs common reduced matrices and one permitted left
input covering **all** selected premises and the conclusion for each
permitted right input. Matching each premise separately can fail.

* **One implementation.** [`Shallow.NamedClaim.holds_iff`][shallow] uses
  the checked body in the declaration's runtime. `Claim.run` observes
  that runtime. `Claim.value` uses a generic interpretation. An
  active assertion, lemma or theorem (§§6.4, 7.11) creates a typed
  obligation. The [polymorphic client](lem-shallow.md#polymorphic-claims)
  proves §6.4’s `append_empty` for every type and list using the parsed
  append equations and an explicit interpretation of equality.
  [`Standard.Examples.both_targets` and `refuted`][example] give a true and
  a false claim from the same successful link.
  For a larger source interval, the [mapped relation reader](../../../Silmaril/Logic/Lem/Indreln/Source/Mapped/Whole/Inputs/Thms.lean)
  checks the pinned input law on the 16 grouped jobs of the OCaml Light
  replay. [The relation guide](lem-indreln.md#mapped-premises-in-ocaml-light)
  distinguishes the kernel results from the measured link.
* **A class of implementations.** A [Core sentence][sentence] closes over
  term and type assignments. A [development](lem-development.md) restricts
  interpretations by a contract. [`pinned_range`][models] identifies which
  old models survive installation. [`pin_not_conservative`][pinexample]
  exhibits an inhabited extension that loses an old countermodel. Check
  existence and coverage of intended models before inferring general laws
  from a shallow observation.
* **Semantic transfer.** [`hol_entails`, `hol4_entails`,
  `isabelle_entails`][targets] preserve and reflect consequence in the
  contract-restricted target institutions. `Linked.named_targets` uses
  the pinned runtime and a successful claim lookup. [HOL specialization][hol]
  checks variable and global slots. [HOL4 `named_iff`][hol4] requires
  standard carriers and agreement at the named link. [Isabelle
  `represented_valid`][isa] requires a representing reduct of a model of
  the four HOL schemas. [`Target.borrow`][borrow] permits extra facts when
  each admitted premise model has one expansion satisfying them together.
  Across source selections, [`CrossTarget.Linked.entails_agree`][paired]
  requires common carriers and symbol-by-symbol runtime agreement on
  the shared fragment at every assignment.
* **Emitted terms.** [`Checked.hol4` and `Checked.isabelle`][emitted]
  start from validated fields for a closed monomorphic term. They
  require an admitted source interpretation and target agreement on
  the uses or a representing model. The [native replay](lem-emitted.md)
  rejects a well-typed swap of two list heads. File bytes, native
  parsing and extraction of the fields are outside the Lean theorem.
* **Proof transfer (§§3.4, 4.2–3).** [`Core.ToHOL.entails_of_proves`][sorted]
  uses a sorted HOL proof in a common context. [`Sequents.of_hol`,
  `Sequents.of_isabelle` and `of_hol4`][cert] require internal derivations,
  checked term bindings and justified hypotheses. For a concrete
  [Isabelle product proof][prod], `sameRight_of_eq` uses equality of the
  second components to prove the linked comparison true. The [Word
  theories](lem-words.md#complete-word-and-machine_word-theories-in-hol4-and-isabelle2026)
  also have external prover checks and a separating bit-field example.
  For full backend correctness, relate the generated auxiliary goals, declarations and
  prover proofs to these certificates. Neither general proof completeness
  nor correctness of the external compilers and kernels follows.
  OCaml execution, Coq and document generation are outside these results.

## Keeping the map current

For a new form, record the manual section, the actual grammar or checker
decision, a source witness, the semantic theorem and its premises. Include
a rejected or separating case when weakening a premise. Keep corpus numbers
in the [audit](lem.md). Run the parser, inventory, shallow client and
graph checks from the repository root.

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Lem.Surface.Tests +Silmaril.Logic.Lem.Surface.Parser.Certificate.Tests +Silmaril.Logic.Lem.Resolution.Modules.Lexical.Coverage +Silmaril.Logic.Lem.Shallow.WholeExamples +Silmaril.LogicGraph.Consequence.Lem.Development.Defs'
```

For a [separating file](#where-the-source-rules-stop), run
`"$LEM/bin/lem" -lib "$LEM/library" -hol demo.lem` and repeat with
`-isa`, where `LEM` is the absolute path to the built pin.
Compare `Elaboration.parseSources`, `Standard.linkSources` and, on
success, `Reconstruction.Whole.reportLinked` for each selection.
This example checks the boundary of the ordinary linker at the
[tested revision][baseline] without evaluating a quantifier. Compare
the [kernel proofs for the same sized lemma](../../../Silmaril/Logic/Lem/Shallow/Sized/Tests.lean)
through the terminal file reader.

```lean
module
import Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
open Silmaril.Logic.Lem
open scoped Shallow

private def sized := lem_files% ["demo.lem" =>
  "lemma p : forall f v. if (f : vector bool ''n -> bool) v then f v else true\n"]
private def fixed := lem_files% ["demo.lem" =>
  "lemma p : forall f v. if (f : vector bool 2 -> bool) v then f v else true\n"]

noncomputable section

example : (Standard.linkFiles .hol fixed.val (some Standard.fullPredicates)).isOk = true := by lem_rfl
example : (Standard.linkFiles .isabelle fixed.val (some Standard.fullPredicates)).isOk = true := by lem_rfl
example : (Standard.linkFiles .hol sized.val (some Standard.fullPredicates)).isOk = false := by lem_rfl
example : (Standard.linkFiles .isabelle sized.val (some Standard.fullPredicates)).isOk = false := by lem_rfl
```

For the existential, one can also rule out **every** derivation in
the current [sized claim judgment](../../../Silmaril/Logic/Lem/Shallow/Sized/Defs.lean).
Only a leading universal can move into the context. Type conversions
in the numeric rules leave the expression unchanged. The second
example supplies witnesses in the mathematical carriers at every width.

```lean
module
import Silmaril.Logic.Lem.Shallow.Sized.Defs
open Silmaril.Logic.Lem

private theorem noQuant {F s} {gs : Numeric.Source.Resolution F s}
    {ls e a term k} (h : Numeric.Source.LowersIn gs ls e (a := a) term k)
    (q : Bool) (bs : List (Surface.Binder Surface.Expr)) (body : Surface.Expr) :
    e ≠ .quant q bs body := by
  induction h <;> first | assumption | (intro eq; cases eq)

private theorem matrix {ns bs body ls node}
    (h : Elaboration.MatrixScope ns (.quant false bs body) ls node) :
    node = .quant false bs body := by
  cases h with
  | closed => rfl
  | universal h => simp [Elaboration.leadingUniversal] at h

example {w ns bs body} (q : Shallow.Sized.ClaimBody w ns (.quant false bs body)) : False :=
  noQuant q.checked.lowers false bs body (matrix q.closes.scope)

example (n : Nat) : ∃ (f : (Fin n → Bool) → Bool) (v : Fin n → Bool), f v = true :=
  ⟨fun _ => true, fun _ => false, rfl⟩
```

[binders]: ../../../Silmaril/Logic/Lem/NameRestriction/Binders.lean
[sites]: ../../../Silmaril/Logic/Lem/NameRestriction/Defs.lean
[rules]: ../../../Silmaril/Logic/Lem/NameRestriction/Rule.lean
[name-tests]: ../../../Silmaril/Logic/Lem/NameRestriction/Tests.lean
[names]: ../../../Silmaril/Logic/Lem/NameRestriction/Thms.lean
[name-test]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/syntactic_tests.ml#L65-L105
[manual]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/doc/built-doc/lem-manual.html
[cambridge]: https://www.cl.cam.ac.uk/~pes20/lem/built-doc/lem-manual.html
[ott]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/language/lem.ott#L1772-L2588
[lex]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/lexer.mll#L251-L257
[parser]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/parser.mly#L317-L339
[lit]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L908-L939
[specs]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L1734-L1813
[driver]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L402-L445
[trans]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/target_trans.ml
[rename]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L286-L302
[dot]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L803-L885
[termination]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typed_ast_syntax.ml#L1217-L1240
[stddefs]: ../../../Silmaril/Logic/Lem/Standard/Defs.lean
[standard]: ../../../Silmaril/Logic/Lem/Standard/Thms.lean
[example]: ../../../Silmaril/Logic/Lem/Standard/Examples/Thms.lean
[lexer]: ../../../Silmaril/Logic/Lem/Surface/Lexer/Thms.lean
[program]: ../../../Silmaril/Logic/Lem/Surface/Parser/Program/Thms.lean
[parse-length]: ../../../Silmaril/Logic/Lem/Surface/Parser/Thms.lean
[lexical]: ../../../Silmaril/Logic/Lem/Resolution/Modules/Lexical/Defs.lean
[lexical-thms]: ../../../Silmaril/Logic/Lem/Resolution/Modules/Lexical/Thms.lean
[lexical-tests]: ../../../Silmaril/Logic/Lem/Resolution/Modules/Lexical/Tests.lean
[decl-inventory]: ../../../Silmaril/Logic/Lem/Resolution/Modules/Lexical/Coverage.lean
[ast-decls]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/ast.ml#L409-L565
[pin-methods]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L2498-L2550
[pin-flag]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3052-L3054
[external-meaning]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Thms.lean
[scope-thms]: ../../../Silmaril/Logic/Lem/Resolution/Modules/Thms.lean
[scope-continue]: ../../../Silmaril/Logic/Lem/Development/Continuation/Standard.lean
[scope-replay]: ../../../tests/lem/link.py
[scope-check]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L3100-L3149
[scope-union]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/finite_map.ml#L103-L104
[scope-ctxt]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck_ctxt.ml#L209-L225
[scope-driver]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L421-L445
[scope-ast]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/ast_util.ml#L207-L213
[scope-resolved]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/backend_common.ml#L343-L354
[scope-lookup]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/typecheck.ml#L233-L240
[imports]: ../../../Silmaril/Logic/Lem/Surface/Thms.lean
[files]: ../../../Silmaril/Logic/Lem/Elaboration/File/Defs.lean
[layout]: ../../../Silmaril/Logic/Lem/Elaboration/Layout/Defs.lean
[code]: ../../../Silmaril/Logic/Lem/Elaboration/Code/Defs.lean
[elab]: ../../../Silmaril/Logic/Lem/Elaboration/Thms.lean
[isolate]: ../../../Silmaril/Logic/Lem/Scheduling/Isolation/Thms.lean
[iso-standard]: ../../../Silmaril/Logic/Lem/Scheduling/Isolation/Standard.lean
[iso-test]: ../../../Silmaril/Logic/Lem/Scheduling/Isolation/Tests.lean
[priority]: ../../../Silmaril/Logic/Lem/Scheduling/Priority/Defs.lean
[factory]: ../../../Silmaril/Logic/Lem/Classes/Adapter/History/Thms.lean
[final]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L467-L476
[schedule]: ../../../Silmaril/Logic/Lem/Scheduling/Thms.lean
[schedule-std]: ../../../Silmaril/Logic/Lem/Scheduling/Standard.lean
[schedule-example]: ../../../Silmaril/Logic/Lem/Scheduling/Examples.lean
[deps]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/module_dependencies.ml#L140-L185
[resolved]: ../../../Silmaril/Logic/Lem/Elaboration/Resolve/Defs.lean
[lowers]: ../../../Silmaril/Logic/Lem/Elaboration/Expression/Defs.lean
[core]: ../../../Silmaril/Logic/Lem/Core/Thms.lean
[resolution]: ../../../Silmaril/Logic/Lem/Resolution/Thms.lean
[prefix]: ../../../Silmaril/Logic/Lem/Datatype/Adapter/Expression/Paths.lean
[view]: ../../../Silmaril/Logic/Lem/Classes/Link/Thms.lean
[hidden]: ../../../Silmaril/Logic/Lem/Resolution/Examples.lean
[infer]: ../../../Silmaril/Logic/Lem/Inference/Thms.lean
[class]: ../../../Silmaril/Logic/Lem/Classes/Resolution/Thms.lean
[grouping]: ../../../Silmaril/Logic/Lem/Classes/Grouping/Thms.lean
[tuples]: ../../../Silmaril/Logic/Lem/Elaboration/Resolve/Thms.lean
[match]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L969-L999
[reports]: ../../../Silmaril/Logic/Lem/Classes/Adapter/Thms.lean
[prereqs]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/types.ml#L1056-L1091
[size]: ../../../Silmaril/Logic/Lem/Numeric/Solver/Thms.lean
[data]: ../../../Silmaril/Logic/Lem/Datatype/Adapter/Thms.lean
[pat]: ../../../Silmaril/Logic/Lem/Pattern/Thms.lean
[sugar]: ../../../Silmaril/Logic/Lem/Sugar/Adapter/Thms.lean
[partial]: ../../../Silmaril/Logic/Lem/Recursion/Partial/Thms.lean
[rec]: ../../../Silmaril/Logic/Lem/Development/Recursive/Thms.lean
[rel]: ../../../Silmaril/Logic/Lem/Indreln/Ground/Thms.lean
[search]: ../../../Silmaril/Logic/Lem/Indreln/Generation/Schedule/Thms.lean
[inline]: ../../../Silmaril/Logic/Lem/Directives/Inline/Thms.lean
[shallow]: ../../../Silmaril/Logic/Lem/Shallow/Thms.lean
[sentence]: ../../../Silmaril/Logic/Lem/Core/Institution/Defs.lean
[models]: ../../../Silmaril/Logic/Lem/Development/Source/Thms.lean
[pinexample]: ../../../Silmaril/Logic/Lem/Development/Examples/Thms.lean
[targets]: ../../../Silmaril/Logic/Lem/Development/Targets/Instances.lean
[hol]: ../../../Silmaril/Logic/Lem/ToHOL/Thms.lean
[isa]: ../../../Silmaril/Logic/Lem/ToIsabelle/Comparison.lean
[borrow]: ../../../Silmaril/Logic/Lem/Development/Targets/Thms.lean
[cert]: ../../../Silmaril/Logic/Lem/Development/Targets/Certificates.lean
[hol4]: ../../../Silmaril/Logic/HOL4/FromLem/Family/Thms.lean
[syntax]: ../../../Silmaril/Logic/Lem/Core/Defs.lean
[sorted]: ../../../Silmaril/Logic/Lem/Core/Institution/Thms.lean
[prod]: ../../../Silmaril/Logic/Lem/ToIsabelle/Basic/Thms.lean
[type-end]: ../../../Silmaril/Logic/Lem/Surface/Parser/Boundary/Thms.lean
[pat-end]: ../../../Silmaril/Logic/Lem/Surface/Parser/Patterns/Complete/Thms.lean
[chain-def]: ../../../Silmaril/Logic/Lem/Scheduling/Isolation/Defs.lean
[chain]: ../../../Silmaril/Logic/Lem/Scheduling/Isolation/Chains.lean
[chain-check]: ../../../Silmaril/Logic/Lem/Scheduling/Isolation/Check.lean
[shape]: ../../../Silmaril/Logic/Lem/Elaboration/Shape/Thms.lean
[fits]: ../../../Silmaril/Logic/Lem/Elaboration/Shape/Instance/Thms.lean
[mixed]: ../../../Silmaril/Logic/Lem/Numeric/Adapter/Constrained/Thms.lean
[tot]: ../../../Silmaril/Logic/Lem/Development/Recursive/Total.lean
[paired]: ../../../Silmaril/Logic/Lem/CrossTarget/Thms.lean
[offset]: ../../../Silmaril/Logic/Lem/Pattern/NominalNat/Thms.lean
[emitted]: ../../../Silmaril/Logic/Lem/Standard/VerifiedTargets/Emitted/Thms.lean

[occurrences]: ../../../Silmaril/Logic/Lem/Pattern/Occurrence/Thms.lean
[finite-matrix]: ../../../Silmaril/Logic/Lem/Pattern/Coverage/Finite/Thms.lean
[typed-names]: ../../../Silmaril/Logic/Lem/Pattern/Source/Names/Thms.lean
[reader-names]: ../../../Silmaril/Logic/Lem/Pattern/Source/Names/Defs.lean
[typed-name-tests]: ../../../Silmaril/Logic/Lem/Pattern/Source/Names/Tests.lean
[published-names]: ../../../Silmaril/Logic/Lem/NameRestriction/Declarations.lean
[numeric-names]: ../../../Silmaril/Logic/Lem/Numeric/Adapter/Names/Thms.lean
[match-names]: ../../../Silmaril/Logic/Lem/NameRestriction/Matches.lean
[inactive-names]: ../../../Silmaril/Logic/Lem/NameRestriction/Inactive.lean
[name-pass]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/main.ml#L229-L250
[name-walk]: https://github.com/rems-project/lem/blob/3802cb04b53d5f1096a464e51ecbfb2a750a7ccd/src/macro_expander.ml#L340-L375
[recon-def]: ../../../Silmaril/Logic/Lem/Reconstruction/Defs.lean
[recon-eq]: ../../../Silmaril/Logic/Lem/Reconstruction/Recover.lean
[recon]: ../../../Silmaril/Logic/Lem/Reconstruction/Thms.lean
[recon-link]: ../../../Silmaril/Logic/Lem/Reconstruction/Link.lean
[recon-std]: ../../../Silmaril/Logic/Lem/Reconstruction/Standard.lean
[recon-ex]: ../../../Silmaril/Logic/Lem/Reconstruction/Examples/Thms.lean
[recon-test]: ../../../Silmaril/Logic/Lem/Reconstruction/Tests.lean
[recon-src]: ../../../Silmaril/Logic/Lem/Reconstruction/Source/Thms.lean
[recon-meaning]: ../../../Silmaril/Logic/Lem/Reconstruction/Meaning/Thms.lean
[meaning-ex]: ../../../Silmaril/Logic/Lem/Reconstruction/Meaning/Examples.lean
