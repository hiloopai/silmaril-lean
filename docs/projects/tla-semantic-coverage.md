# TLA+ reference-to-Lean coverage

The baseline is `main` at `0fb2aaa45dd9d6a5f13cc20d8ca5952adf51174c`
(2026-11-30). The tables record scoped evidence for the mathematical TLA+
source path and name the first unverified boundary where it matters.
[Main snapshot](https://github.com/hiloopai/silmaril-lean/tree/0fb2aaa45dd9d6a5f13cc20d8ca5952adf51174c)

## References and evidence

| Reference | Audit boundary |
| --- | --- |
| *Specifying Systems*, PDF SHA-256 `34883e30182414d08923852c129fd530e889a3f819ad05ebfebde4aefe3d661d` | Chapters 15–18 supply grammar, operators, modules and standard libraries. Chapters 4–5 and 8–10 supply instantiation, refinement and behavior examples. [Pinned book](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf) |
| *TLA+ Version 2: A Preliminary Guide*, 11 December 2018, PDF SHA-256 `ace1b572ff0c80965de6db654dae69847ec63debe11c595c428d7367ea194951` | Extends the book with recursive operators, `LAMBDA`, named statements, Leibniz substitution restrictions, subexpression names and structured proofs. Sections 2–8 supply the operator, module and proof boundaries below. [Pinned guide](https://lamport.azurewebsites.net/tla/tla2-guide.pdf) |
| SANY at TLA+ revision `bc1b506bdcad80bb518bf3776a9161c34ff0fc4c` | The JavaCC oracle compares syntax verdicts. Separate SANY calls compare semantic frontend verdicts and selected level summaries. Source acceptance and frontend differences are recorded against that revision. The proof guide's supplemental citation probes use the separately pinned v1.7.4 jar. TLC execution is a separate tool contract. [Parser provenance](tla-parser.md#validation-and-provenance) · [Semantic and level oracle](tla-named-functions.md#checks) · [Proof citation probes](tla-proof-front-end.md#verification) |

| Evidence | What the gate establishes |
| --- | --- |
| **Parse** | Complete source bytes yield a `Surface` tree. A proof tree can be present here. |
| **Resolve** | A selected profile finds bindings, arities and home sites in a supplied module graph. The registry can contain projected modules or signature-only dependencies. |
| **Level** | A checked resolved site gets a constant, state, action or temporal level under the supplied signatures and substitution constraints. A theorem statement can have a level before it has a denotation. |
| **Lower** | A supported selected definition or statement becomes a value, state predicate, endpoint relation or behavior formula in a specified interpretation. Successful selection can precede a theorem characterizing its result. |
| **Mathematical semantics** | Lean checks a law over the stated carrier, valuation and policies. Standalone laws can hold independently of a source pass. |
| **Intact checked property** | A Lean theorem is tied to a selection from hash-checked, unedited source, with any projection, signature or interpretation premise stated. The theorem may characterize a denotation or establish an entailment on behaviors. |
| **Proof-language support** | A source proof is prepared, its citations are scoped, and supported derivations earn certificates. Preparation, certification and separately supplied Lean evidence have distinct statuses. SANY provides frontend evidence. |

## Surface gates

| Construct and reference | Landed evidence and boundary |
| --- | --- |
| Source grammar, lexemes, and layout, ch. 15 | `Surface.Parser.parseModule` and `parseExpr` consume complete inputs and return lexical, syntax, precedence or unsupported diagnostics with byte spans. The AST preserves binder forms, symbolic fixity, nested product grouping, old-value and path nodes, module units and proof trees. It omits source ranges and comments. [Surface inventory](tla.md#tla-surface-syntax) · [Pinned SANY grammar](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/javacc/tla%2B.jj) |
| Syntax compatibility and remaining gates, §§15.2–15.3 | Native complete-input policy rejects arbitrary prelude text, the `--->` pragma, trailing text and a second top-level unit. Surface v1 has additional limits on permissive SANY labels, empty or multi-body angle forms, bare index payloads, fairness lambdas and base-prefixed decimal pieces. Set grammar ambiguities, label precedence, prefix minus, fairness subscripts and definition boundaries have documented comparison cases. These are syntax verdicts. The pinned Java oracle calls the JavaCC parser directly. SANY semantic resolution and TLC evaluation are separate checks. [Grammar and comparison cases](tla-parser.md) |
| Serialized trees | Surface S-expression v1 checks tree, text and UTF-8 byte round trips and exact re-encoding of successful decodes. Reconstructing source text and proving source denotation correspondence are separate. [Codec contract](tla-surface-sexp.md#lean-contract) |

## Data and operators

The named source evaluator takes `DataOperations` for numerals, membership,
enumeration, separation, image and a fixed choice policy. The pure-set
adapter takes a caller-supplied numeral interpretation. The tagged adapter
has recognized-set laws and fixed policies for malformed operands.
`Collections.lowerState` and `Collections.lowerAction` opt in to collection
construction, graph access and ordered updates. The tagged adapter uses fixed
policies for values outside the corresponding operation laws.
[DataElab adapters](tla-data-elab.md#values-and-admitted-syntax) ·
[Collection entry point](tla-data-elab.md#state-level-collection-expressions)

| Construct and reference | Mathematical evidence | Source coverage and next boundary |
| --- | --- | --- |
| Common value carrier, equality, membership, §§6.1–6.2, 16.1.6 | `Data.Model.ext_iff` characterizes equality for every value in the pure-set model. `Tagged.Value.set_eq_iff` characterizes equality of recognized set values. Tagged equality is Lean equality, including on mixed values. [Pure-set laws](tla-data.md) · [Tagged contracts](tla-tagged-values.md) | DataElab lowers equality, inequality, membership and nonmembership using Lean equality and supplied membership. Its evaluation interface imposes no global set extensionality. The tagged adapter gives conditional set extensionality and membership laws. |
| `TRUE`, `FALSE`, `BOOLEAN`, logical operators and junction lists, §§16.1.1–3 | Tagged Boolean embedding, exact Boolean membership, `isTrue`, proposition reification, negation and conjunction laws. DataElab’s `Booleans` carries true/false, a holds predicate, and invalid-operand policy. | DataElab lowers those constants, negation, conjunction, disjunction, implication, equivalence and aligned junctions. The caller must supply the chosen Boolean interpretation. See the [Boolean audit](#tagged-values-and-reference-fit). |
| IF, CASE and OTHER, §16.1.4 | DataElab evaluates IF at a Boolean guard. CASE applies the model's choice to the **result values** of all true arms, with OTHER or empty choice when all guards are false. Both forms use a caller policy for ill-typed guards. | The native CASE gate covers overlap, both no-arm results, ill-typed guards and action operands. The original MemQWr lowers through Sequences.Tail. [CASE equations and source gate](tla-data-elab.md#values-and-admitted-syntax) |
| Set enumeration and algebra, §§6.1, 16.1.6 | The pure-set model and tagged sets cover enumeration, binary union, intersection, difference, subset, `UNION` and `SUBSET`. The tagged laws characterize extensional membership and inclusion on arbitrary set-valued operands, including empty sets. | Native DataElab collections lower all these operators. The tagged profile uses a fixed policy for unrecognized operands. [Source denotations and premises](#row-1-set-algebra-products-and-case) |
| Filtering and set image, §16.1.6 | Both value layers supply separation and bounded mathematical image over arbitrary predicates/functions. | The core lowers one-name filters and images. Collections also lower tuple filters and grouped or tuple images. Tuple filters select by exact arity, and images project the fixed no-witness choice when destructuring fails. All domains are evaluated outside the binders. [Binder semantics](tla-data-elab.md#grouped-and-tuple-binders) |
| Rigid `∀` and `∃`, §§1.3, 16.1.1 | The pure-set model gives bounded and unbounded laws, including empty-domain truth and falsehood. These are rigid witnesses in a common carrier. | DataElab lowers plain-name binders in both forms, including multiple groups and independent names sharing a bound. The collection profile adds bounded tuple patterns with exact tuple membership. Temporal witnesses have a separate row. |
| `CHOOSE`, §§6.6, 16.1.2, (16.1)–(16.2) | `ChoicePolicy` has a witness law and extensional congruence. All unsatisfiable predicates yield the same model-fixed choice on false. Bounded choice uses the conjunction with membership. | DataElab lowers plain identifier choice with or without a bound. The collection profile also lowers tuple choice in both forms and permits an arbitrary no-witness result. The same policy must serve every valuation. |
| Naturals, signed integers, decimals and strings as literals, §§16.1.10–11, 18.4 | Tagged `integer : Int → Value` has injectivity and a decoder. The character and string embeddings are checked. The value slice supplies neither decimal nor real arithmetic. | Natural literals lower through `DataOperations.numeral`, which embeds `Int.ofNat n` in the tagged adapter. The parser retains exact decimal digits and decoded strings. Resolution and levels visit them. The collection profile lowers strings with the checked character-tuple encoding. Unary minus lowers in the pinned integer profile. Exact decimal lowering remains open. [Integer source gate](tla-integer-arithmetic.md) |
| Bounded function construction, §16.1.7 | `Graph.ofFn` builds a graph on an arbitrary set with exact domain and on-domain lookup, including infinite domains. | The collection profile lowers anonymous bounded constructors with grouped or tuple patterns. Each name is one product coordinate, and each tuple pattern occupies one coordinate. A single pattern uses its original set of keys. The tagged adapter uses a fixed policy for non-set bounds. [Binder semantics](tla-data-elab.md#grouped-and-tuple-binders) |
| Named functions and LET, §§5.5, 6.3, 16.1.5, 16.1.7 and 17.4 | The finite predecessor fragment constructs an exact-domain tagged graph and proves it is the unique value satisfying the reference CHOOSE equation. | The pinned WriteThroughCache gate resolves all three EXTENDS sources and selects `vmem` at its original unit index. A certified term uses the ordinary collection evaluator and the checked CHOOSE equation on tuple-valued queues. [Named predecessor functions](tla-named-functions.md) |
| `DOMAIN`, application, function identity and function sets, §16.1.7 | Same-domain and pointwise equality imply graph equality. `Value.domain`, `Value.apply` and `SetData.mem_functionSet` have checked equations. Function-set membership requires the exact domain and outputs in the specified range. [Function laws](tla-functions.md) | The collection profile lowers `[S -> T]`, `DOMAIN f`, `f[k]` and multi-index application with a single tuple key. The tagged adapter uses fixed policies on non-set bounds, non-functions and missing application keys. |
| Tuples, products and records, §§16.1.8–9 | A tuple has keys `1..n`, and a record has string keys. `SetData.mem_recordSet` gives exact string-key domain and a lookup in each field’s bound. The checked value entry rejects duplicate labels and non-set bounds through a fixed policy. The empty value-level schema contains exactly the empty graph. [Record-set laws](tla-record-sets.md) | The collection profile lowers tuple literals, record values, record sets and field selection using checked keys. It preserves operand sites and rejects the second occurrence of a duplicate label. Tagged Cartesian products have checked membership and serve grouped binders and explicit source `\X`, including flat chains and nested factors. [Collection lowering](tla-data-elab.md#state-level-collection-expressions) |
| Strings and `STRING`, §16.1.10 | `Value.string` is an injective character-tuple encoding and `Value.string "" = Value.tuple []`. | String literals, record constructors and field selection share the same string-key encoding in the collection profile. `STRING` resolves as a constant-level builtin. `Seq` is available in the sequence profile. Defining the repertoire `Char` and lowering `STRING = Seq(Char)` remain open. |
| Nested and ordered `EXCEPT`, `@`, §§16.1.7–8 | The mathematical EXCEPT layer checks valid paths, single-key specialization, root identity on an encountered missing key, fixed non-function fallback, preserved parent domains and sibling paths, and left-to-right clauses. A repeated nested `@ + 1` path takes the leaf from 10 to 12. | Resolution binds each clause’s `@` in its own RHS, preserving the enclosing binding for nested bases and selectors. Levels join the preceding updated base with the current selector for the old leaf. The collection profile lowers nested and repeated clauses to the ordered path denotation, including dot keys and tuple keys. Whole-operand prime shifts a contained update to the target. A prime that crosses an enclosing `@` binding is diagnosed after expansion. [Source binding and levels](tla-acp-sb-resolution.md#except-and-lexical-) · [EXCEPT laws and pinned SANY/TLC differences](tla-except.md) |

[Boolean, choice and set clauses, §§16.1.1–6](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=311) · [Function clauses, §§16.1.7–11](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=319) · [DataElab source cases](../../Silmaril/Logic/Temporal/TLA/DataElab/Defs.lean)

## Standard modules and profiles

A module spelling enters resolution through an explicit registry edge. A
signature-only module supplies arities, and levels and denotations attach
by its resolved declaration IDs. DataElab expands parsed definitions from
their own bodies. An attested standard-module signature and proof of a
primitive contract serve different roles. In particular, the upstream
`Naturals` and `Integers` stubs identify tool operators and describe their
dummy bodies. The same resolved registry must drive both level checking
and lowering of an intact fixture. [Module resolution](tla-module-resolution.md) · [DataElab external contract](tla-data-elab.md#values-and-admitted-syntax)

| Family and reference | Current evidence | Remaining semantic slice |
| --- | --- | --- |
| Naturals and Integers, §16.1.11, §18.4, Figs. 18.4–18.7 | Tagged integer and natural membership, intervals, arithmetic and order have checked laws. Quotient and remainder satisfy the unique Euclidean decomposition for any integer dividend and a positive integer divisor. Integer powers take natural exponents with `0^0` delegated to the fixed policy. | The opt-in integer signature profile checks declaration identities against both pinned sources and proves parsed quotient, remainder, power, and guarded-state equations. The source gate checks policy behavior for ill-typed inputs and out-of-domain arithmetic. Real and decimal treatment has its own row. [Integer contracts and source gate](tla-integer-arithmetic.md) · [Existing fixture attestations](tla-source-acceptance.md#inputs-and-library-contract) |
| Reals and ProtoReals, §18.4, Figs. 18.5 and 18.8 | Integer arithmetic is a separately checked slice. | Real and decimal embeddings, complete ordered field, division, real exponentiation, infinity sentinels and their stipulated cases remain open. |
| Sequences, §18.1, Fig. 18.1 | The tagged graph profile checks exact sequence domains, `Seq(S)` as the unbounded union over lengths, and `Len`, `Append`, `Head` and `Tail` with explicit fallback policies. `SelectSeq` satisfies ordered filtering on sequences with Boolean tests. [Definitions and laws](tla-sequences.md) | Pinned declaration identities admit the five first-order operators for selected BoundedQueue definitions and direct state-level `SelectSeq` calls with admitted unary actuals. Concatenation, `SubSeq` and general nested `SelectSeq` calls remain open. |
| FiniteSets and Bags, §§18.2–18.3, Figs. 18.2–18.3 | Tagged finiteness satisfies the covering-sequence equation. Guarded cardinality counts distinct members and satisfies the single-member removal recurrence. Bags are positive-multiplicity graphs. `SetToBag`, bag sum and copy counts have checked laws, and finite bag cardinality satisfies the reference `DSum` recursion. [Bag laws](tla-bags.md#mathematical-semantics) | Parsed FiniteSets calls lower by pinned identity. The gate checks duplicate and empty cardinality, `~IsFiniteSet(Nat)`, origin and domain policies. Parsed `SetToBag`, `(+)`, `CopiesIn` and `BagIn` lower from their pinned bodies, and `BagCardinality` by its pinned ID. The gate checks counts, cardinality, empty and absent members, origin and domain policies. `IsABag`, `(-)`, `\sqsubseteq`, `BagUnion`, `SubBag` and `BagOfAll` remain open. [FiniteSets contracts and source gate](tla-finite-sets.md) · [Bags gate](tla-bags.md) |
| RealTime, ch. 9 | The standalone behavior bridge provides denotations over chosen state types. | The standard real-time operators and clock/timer contracts, their imports and any tool comparison remain open. |
| TLC library and configuration, §§14.4, 14.7 | The syntax corpus parses the pinned TLC module. Existing scalar fixture profiles reserve selected library exports. | Singleton functions and override (`:>`, `@@`) have mathematical graph contracts to implement if the library is admitted. Model values, trace APIs and configuration belong to the tool boundary below. [Pinned TLC module](https://github.com/tlaplus/tlaplus/blob/bc1b506bdcad80bb518bf3776a9161c34ff0fc4c/tlatools/org.lamport.tlatools/src/tla2sany/StandardModules/TLC.tla) |
| Apalache and Variants profile, plus alternate standard-module distributions | The pinned scalar Apalache identity admits `:=` as same-sort equality. The resolver can distinguish same-named modules by caller-selected identities. | Supply separate verified registry metadata and denotations for other profiles, including Variants constructions or library overrides. A declared import and its arities alone establish no operator law. [Scalar import profile and pins](tla-elaborator.md#resolving-imports) |

[Sequences, FiniteSets and Bags](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=357) · [Number modules](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=362) · [Real time](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=135)

## Tagged values and reference fit

| Convention | Relation to the reference and proof scope |
| --- | --- |
| Pure sets and separate tagged kinds | The book presents pure ZF membership and extensional equality on the full value universe in §16.1.6. The pure-set `Data.Model` realizes that interface with raw `ZFSet`. Tagged `Value` distinguishes set, integer, Boolean, graph and character encodings. It uses set extensionality with recognized set operands. The raw tagging code is a Lean representation. Cross-kind equality, disjointness, and the absence of members of a non-set value in the tagged relation are claims about this interpretation. |
| Opaque values and set size | Raw codes outside the recognized images remain possible values and unbounded witnesses. Tagged sets can contain values of any kind, including opaque codes. Their payloads are mathematical sets of codes. Separation and image are bounded by a supplied set, and powerset ranges over its subsets. The pure-set no-universal-set theorem and the tagged existence of a value outside each set are checked individually. |
| Graph, tuple, record and string identity | One graph tag represents functions. Equality compares exact domains and outputs. Tuples use integer domains and records use string keys. Strings are tuples of character values, matching §16.1.10, so the empty string is the empty tuple in this interpretation. TLC represents strings as their own tool kind and can enforce representation-specific argument checks. Graph and string equalities therefore need carefully matched oracles. |
| Boolean interpretations | The book requires the moderate guarantees and permits the liberal interpretation. Tagged `isTrue` means equality with `TRUE`, and tagged negation and conjunction use liberal truth. DataElab has a separate caller-supplied `holds` and invalid-operation interface with Boolean and absorbing-value cases. The tagged adapter binds `holds` to `Value.isTrue` and takes a fixed `invalidBoolean` policy for the remaining guards and operands. With tagged membership, an unrecognized bound gives a false existential, vacuous universal and no-witness bounded choice. |
| Stable unspecified results | Equality of arguments suffices for stability of the selected model’s functions. Tagged arithmetic, graph operations and path updates use a configurable `Unspecified` function of the operation and its operands where applicable. The integer slice includes reflexive `≤` even outside the embedded integers and the checked remainder equation for positive integer divisors. Choice depends on the predicate’s extension and has its own shared no-witness value. The separate collection policy receives the original operands. The record-set case also receives the validation error. Source lowering rejects duplicate field labels. Out-of-domain graph application uses the chosen policy. Updating a recognized graph at a missing key preserves the graph. A non-function `EXCEPT` step composes the tagged application and update policies, while TLC can reject it. |
| Mathematical and source interpretation | Proofs about a particular carrier or explicit primitive policy inherit those choices. A source-semantic correspondence theorem must specify the admitted model laws, Boolean profile and syntax. The current APIs support representative checked equations. Whole-language correspondence with the book, SANY or TLC remains open. |

[Book §§6.1–2 and 16.1.2–3](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=83) · [Boolean options and choice](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=312) · [Tagged value contracts](tla-tagged-values.md) · [Function contracts](tla-functions.md) · [Pinned EXCEPT comparison](tla-except.md#clause-and-path-semantics)

## Modules, binding and levels

| Construct and reference | Landed source evidence | Remaining meaning or proof |
| --- | --- | --- |
| Lexical names, declarations and references, §§17.1, 17.3, 17.5.2 | Resolution checks scopes, arities, fixity and visible declaration order and retains declaration IDs, role and home paths. DataElab separates `CONSTANT` value and `VARIABLE` reads into rigid and flexible assignments. Positive-arity CONSTANT operators have a caller-supplied primitive contract on admitted IDs. | Valuation assumptions and their validation remain caller premises. Add source-level identity transport where needed for instantiation and adequacy. |
| Operator definitions, LET and operator arguments, §§16.1.5, 17.1, 17.4, 17.5.3 | Resolution distinguishes operator slots from expression slots. DataElab expands source definitions at their home sites, including LOCAL dependencies, lexical LET capture, expression substitution, operator forwarding and supported lambda actuals. Witness slots are fresh on expansion. | Levels tracks the intrinsic levels and positional constraints of supported operator arguments and follows forwarding by binding ID. General modal substitution and higher-order primitive signatures remain open. The external primitive slot currently admits expression arguments. The expansion depth limit diagnoses the supported nonrecursive traversal. |
| `EXTENDS`, LOCAL, library identity and top-level visibility, §§17.5.1, 17.7 | A caller-supplied graph of parsed modules or signature entries is checked for cycles, conflicting origins, arities and identity-preserving diamond imports. LOCAL bodies can be used from their home module. | Module lookup and source provenance are caller attestations. HourClock shares its checked registry from levels through lowering. A general correspondence theorem on exports and assumptions remains open. Nested submodule visibility is deferred. |
| `INSTANCE`, explicit and implicit `WITH`, §§4.2, 17.5.5, 17.8 | `Resolution.Instances.check` checks module-level named, anonymous and LOCAL instances, per-segment arities and simultaneous substitutions, including the supported pointwise first-order operator replacements. Its paired levels and registry drive `DataElab.Instances` core and collection selectors for closed nullary source definitions calling generated members. Replay uses home bodies and captured host replacement sites and IDs, including nested frames. The temporal selector also replays lexical `\EE` with scalar arguments and per-instance level annotations. [Resolution](tla-module-instantiation.md) · [Denotation and regressions](tla-instance-denotation.md) | Ordinary definitions can replay from instancees containing anonymous proof-free expression theorems. Those statements are checked at home and add no instance members. Substituted assumptions and theorems, direct synthetic-member selection, wider operator-valued WITH, LET INSTANCE, and submodule scope remain open. Replay of ENABLED, fairness and flexible universal quantification needs the reference bound-successor and Leibniz rules. |
| Recursive operators, named bounded functions and submodules, §§5.5, 6.3–6.5, 17.5.4, 17.5.7 | Surface keeps `RECURSIVE`, function definition heads and nested modules. The collection profile lowers anonymous bounded functions, including grouped and tuple binders. The opt-in named-function profile resolves and level-checks single-index LET declarations. Its source bridge admits the certified `vmem` predecessor shape. [Fixed-point contract](tla-named-functions.md) | Top-level named functions, recursive operators, wider recursive bodies and submodule import/export scope remain open. |
| Four expression levels and modal constraints, §17.2 | `Levels.check` provides summaries with result floors, contributing arguments, and ceilings on expression and operator slots. It checks the argument levels required by abstract operator applications. It checks prime, action brackets, enabledness, LET captures, EXCEPT, flexible quantifiers, fairness and leads-to, including unused reachable definitions. [Level rules](tla-expression-levels.md) | Endpoint selectors check the registry they lower. Replay retains annotations by instance path and admits flexible existential bodies subject to the non-action constraint. Action composition, guarantees and higher-order actuals with operator slots remain outside the level profile. |
| `ASSUME`, `THEOREM`, `ASSUME/PROVE` and proof references, §§17.5.6, 17.6 and TLA+2 | Surface represents statements, declarations, labels, selectors, directives and hierarchical steps. Expression-statement profiles retain source unit sites. The WriteThroughCache gate checks the levels of both original anonymous, proof-free theorem bodies. `Assumptions` lowers a selected anonymous expression assumption. `ProofFrontEnd` prepares a separate constant-level profile. | Named and inherited assumption satisfaction across module graphs, `NEW`, nested and boxed hypotheses, general statement and proof selectors, and whole-module validity remain open. See [Structured proof support](#structured-proof-support). |

[Book ch. 17](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=335) · [Instantiation semantics](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=352) · [TLA+ Version 2](https://lamport.azurewebsites.net/tla/tla2.html) · [Resolution profile](tla-module-resolution.md) · [Level rules](tla-expression-levels.md) · [Data lowering](tla-data-elab.md)

## Temporal semantics and source lowering

`DataBridge.scope Rigid Flex` specializes General TLA to one chosen value
carrier. The bridge consumes caller-supplied state and endpoint denotations.
A source interpretation fixes its model, policies and rigid assignments
by declaration ID throughout a run, with a flexible valuation per instant.
`Endpoints.lowerState` admits constant and state definitions.
`Endpoints.lowerAction` admits action definitions and uses the same rigid
valuation at both endpoints. The pinned HourClock fixture bridges `HCini`
and raw `HCnxt`. The pinned ACP_SB fixture bridges `Init` and `TypeInv`
as state predicates, checks `TypeInv` preservation across raw `progN`,
and proves that the lowered `Spec` entails `[]TypeInv`.
`DataElab.Temporal` adds a separate checked bridge
from supported named mathematical expressions to Simple TLA.
[Temporal lowering](tla-data-temporal.md)
[Data bridge](tla-data-bridge.md) · [Endpoint laws](tla-data-elab.md#checked-source-and-target-evaluation)

| Construct and reference | Landed temporal evidence | Source and proof boundary |
| --- | --- | --- |
| Constants, state expressions and prime, §§16.2.1–3 | Standalone `Action.current` and `prime` and DataBridge distinguish endpoints. DataElab’s action selector checks levels on the same registry it lowers. `Term.eval_prime` shifts the entire expanded operand to the target map, keeping rigid assignments and surrounding witnesses fixed. `CheckedAction.eval_diagonal` covers equal endpoints. | The original single-state entry rejects prime. Checked state selection rejects a retained prime, and action selection rejects retained nested primes. In-memory regressions cover compound LET actuals, witness scope and INSTANCE replay of primed replacements and actuals. The separate temporal entry points lower the modal forms below. [Endpoint rules and tests](tla-data-elab.md#checked-source-and-target-evaluation) |
| Raw steps, `UNCHANGED`, `[A]_e` and `⟨A⟩_e`, §16.2.3 | Standalone relations give observation equality, bracket disjunction and changing angle steps. The scalar importer supports `[][A]_e` for its checked actions and scalar or flat tuple observations. | Checked temporal lowering admits UNCHANGED and raw square and angle actions with a data state observation or flat tuple of observations. A bracket observing only some coordinates can admit changes to others. |
| `ENABLED` and action composition, §16.2.3 and §7.3 | Standalone enabledness quantifies over all successor states. General TLA represents it explicitly and checks satisfaction under injective flexible renaming. | Checked temporal lowering admits ENABLED over a supported action and quantifies over all flexible assignments. Source action composition remains open and requires a common intermediate state. Substitution or refinement across enabledness needs bound-successor handling or the appropriate successor-lifting premise. |
| Always, eventually, leads-to, and guarantees, §16.2.4 and §10.7 | Simple and General TLA give suffix semantics for always and derived temporal operators. Simple TLA supplies eventually and leads-to laws. The scalar source importer supports a temporal fragment made of square-action always, conjunctions with state predicates, aliases and fairness clauses. | Checked temporal lowering admits named formulas with temporal Boolean composition, always, eventually and leads-to. Lifting modal forms through parameterized operators and lowering guarantees remain open. |
| Rigid temporal and flexible `\EE`/`\AA` quantification, §§8.8, 16.2.4 | General TLA has rigid and flexible quantifiers, product-state hiding up to stuttering and checked semantic introduction/elimination rules. Rigid quantification fixes a value for the witness. Flexible quantification can vary it along an extended behavior. | Checked temporal lowering uses resolved witness slots for unbounded and data-bounded rigid value quantifiers. Domains are checked at state level or below in the outer scope. Checked flexible hiding uses lexical state coordinates and quantifies over extended behaviors with stutter-equivalent visible projections. Universal hiding is its dual in standalone lowering. Replay supports flexible existential hiding, and tuple patterns remain outside the profile. [Admitted quantifiers](tla-data-temporal.md) |
| WF and SF, §§8.4, 8.6, 16.2.4 | Standalone formulas and theorems characterize continuous and recurrent enablement of angle steps. The scalar source importer checks explicit WF/SF and uses full typed successor spaces. | Checked temporal lowering admits WF/SF with a data state observation and a supported step, using the same model and policy throughout. LiveHourClock proves recurrent changing steps from the lowered weak-fair specification. |
| Stuttering, refinement, auxiliary variables and proof rules, §§8.1–3, 8.9, 10.7–8 | Standalone TLA proves common-expansion stutter equivalence, its agreement with Lamport's canonical reduction, whole-state stutter invariance, hiding and scope-map satisfaction, semantic state-map refinement and selected auxiliary-variable results. Semantic Figure 5 rules TLA1/2, INV1/2, WF1/2, SF1/2, STL1–6 and Lattice, and Figure 9 introduction/elimination results are checked over denotational formulas. | Named refinement substitutions, general auxiliary-variable existence, machine closure and completeness remain open. The constant-level source certificates below have no temporal rule profile. |

[Book action and temporal operators](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=330) · [Book quantification](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=127) · [Standalone audit against the TLA paper](tla-lamport-audit.md) · [Scalar temporal fragment](tla-elaborator.md#temporal-definitions)

## Structured proof support

The surface parser retains TLA+2 hierarchical and leaf forms in
[ProofSteps.tla](../../tests/semantics/tla-parser/ProofSteps.tla).
`ProofFrontEnd.prepare` builds constant-level obligations within one module,
using preceding expression assumptions and flat `ASSUME … PROVE` hypotheses.
`Context.checkExact_sound` certifies exact reuse and one certified conditional
rule per leaf with all its premises supplied by cited facts. Named nested
formula assertions and their QEDs can cite completed earlier assertions in
visible enclosing blocks. A leaf can unfold earlier source operator
definitions named by `DEF`. Unlisted definitions stay hidden, and the
expanded-term equality remains the only soundness evidence. The matching
fragment, definition views and known-fact scope are specified in the proof
guide. Missing, `OMITTED` and `OBVIOUS` leaves can be
prepared and remain unresolved. Supplied Lean evidence proves an interpreted
obligation separately. [Proof profile and soundness](tla-proof-front-end.md#evidence) ·
[Parsed proof regressions](../../Silmaril/Logic/Temporal/TLA/ProofFrontEnd/Examples.lean)

| TLA+2 reference | Missing source proof semantics |
| --- | --- |
| §§6, 7.2–7.3, 7.6 | `USE`/`HIDE` and usable-fact transitions, `DEF` of statement names, relative references, positional and parameterized selectors. Whole owning hypotheses, explicit numeric citations to visible assertions and leaf `DEF` unfolding of earlier operator definitions have a checked slice. |
| §§4.2, 7.4–7.5, 8.2 | Goal and context changes for `NEW`, nested or boxed `ASSUME … PROVE`, `CASE`, `@` steps, `SUFFICES`, `PICK`, `HAVE`, `TAKE`, `WITNESS`, local definitions and proof-local `INSTANCE`. QED can close the supported formula blocks with its own explicit-citation leaf. |
| §§7.7–7.8, 8.3 | Instance theorem facts under substituted assumptions, temporal source proof rules, and whole-module validity. The Lean entailments in the corpus below establish properties of denoted statements under their listed premises. |

## Intact source fixtures

All rows parse the complete pinned source for the named example. The other
parser specimens, including DieHard and VoteProof, have syntax evidence in
the [parser corpus](../../tests/semantics/tla-parser/check.py). The
resolution, levels and lowering columns specify any projection, library
profile or selection. The Lean properties in this table use proofs written in
Lean, including where the original source carries a proof or `OMITTED`. The
[structured proof profile](#structured-proof-support) has separate regressions.

| Fixture and merged evidence | Resolution and levels | Lowering | Checked mathematical property and open boundary |
| --- | --- | --- | --- |
| HourClock and LiveHourClock [#4346](https://github.com/hiloopai/silmaril-lean/pull/4346) | Parsed clock modules with attested Naturals declarations, an empty TLC signature and a TLCExt entry for `CounterExample`. The original anonymous LiveHourClock theorem and `PostCondition` receive levels. | `HCini`, raw `HCnxt`, `HC`, `LSpec`, the intact liveness statement and `ClockSettles`. Selecting `PostCondition` reports the missing `CounterExample` interpretation. | `live_hour_clock` proves `LSpec => AlwaysTick /\ AllTimes /\ TypeInvariance` over arbitrary tagged behaviors for each fixed adapter policy. `lspec_excludes_clock_settles` rules out the rigid existential. The separate HourClock statement has a level check. [Lean fixture](../../tests/semantics/tla-temporal-source/LiveHourClock.lean) · [Pins and contract](tla-data-temporal.md#intact-livehourclock) |
| BoundedQueue [#5042](https://github.com/hiloopai/silmaril-lean/pull/5042) · [#5385](https://github.com/hiloopai/silmaril-lean/pull/5385) | Pinned Naturals and Sequences signature profile. The gate projects the original assumption and `QueueSafety` bodies into anonymous proof-free statement units at their original indices. | `Capacity \in Nat`, `Init`, `TypeOK`, `Next`, `Spec` with `WF_q(Dequeue)`, and `Spec => []TypeOK`. | `capacity_iff` identifies the source assumption with tagged natural membership. `queueSafety` proves the denoted original statement under that assumption and a set-valued `Messages` interpretation. Invariance uses initialization and bracket preservation. A queue liveness property remains open. [Lean fixture](../../tests/semantics/tla-sequence-source/BoundedQueue.lean) · [Source projection and premises](tla-sequences.md#library-identity-and-source-check) |
| ACP_SB [#5390](https://github.com/hiloopai/silmaril-lean/pull/5390) · [#5400](https://github.com/hiloopai/silmaril-lean/pull/5400) | All 40 root units resolve. The separate SANY fixture compares 38 operator levels. | `Init`, `TypeInv`, `progN` and `Spec`, including the original observation and both weak fairness conjuncts. | `progN_preserves_typeInv` covers all eleven raw leaf actions. `spec_entails_always_typeInv` proves `Spec => []TypeInv` under `participants.asSet = some P`, with arbitrary `P`, other rigid values, flexible valuations and fixed adapter policies. Other protocol properties remain open. [Lean fixture](../../tests/semantics/tla-acp-source-acceptance/ACP_SB.lean) · [Level comparison](tla-acp-sb-resolution.md) |
| WriteThroughCache [#5402](https://github.com/hiloopai/silmaril-lean/pull/5402) · [#5648](https://github.com/hiloopai/silmaril-lean/pull/5648) · [#5793](https://github.com/hiloopai/silmaril-lean/pull/5793) · [#5833](https://github.com/hiloopai/silmaril-lean/pull/5833) · [#5849](https://github.com/hiloopai/silmaril-lean/pull/5849) · [#5929](https://github.com/hiloopai/silmaril-lean/pull/5929) | The six-module graph includes the original `Sequences.SelectSeq` body, inherited `Send` and `Reply` at `M` and `Memory.Inner`, the `QLen` assumption and both root theorem bodies. The whole-graph check uses no external level signatures. | Original `Init`, `Next` and `Spec` with both queue branches, the `vmem` certificate and the original six-coordinate bracket. Both original state predicates, including the `Seq` body over `Proc \X MReq`, lower in the intact graph. | Lean checks the endpoint disjunction and behavior equation under the stated tagged premises. The state equations characterize all five `TypeInvariant` conjuncts and the bounded cache agreement in `Coherence`. `write_through_cache_safety` proves the first root theorem over the tagged model, including initialization, all eight Next branches and tuple stuttering. The second root theorem follows by a synchronized hidden-state witness. [Refinement proof and premises](tla-named-functions.md#writethroughcache-refinement) · [Safety proof and premises](tla-named-functions.md#writethroughcache-safety) · [Behavior equations](tla-named-functions.md#writethroughcache-next-and-spec) · [State equations](tla-named-functions.md#writethroughcache-state-predicates) |
| Original `Memory.Spec` [#5575](https://github.com/hiloopai/silmaril-lean/pull/5575) · [#5643](https://github.com/hiloopai/silmaril-lean/pull/5643) · [#5675](https://github.com/hiloopai/silmaril-lean/pull/5675) · [#5711](https://github.com/hiloopai/silmaril-lean/pull/5711) | Parsed `MemoryHost` uses the three pinned memory modules and replays `LM!Spec` through `Inner(mem, ctl, buf)!ISpec`. The semantic SANY comparison checks `Memory.Spec` at temporal level. | Full original `IInit /\ [][INext]_<<memInt, mem, ctl, buf>>` under its three hidden coordinates. The complete anonymous `InternalMemory` theorem statement lowers at unit 8 of the unmodified source. | Under the tagged set and interface-Boolean premises, the bracketed transition is `INext` or equality of the resolved observation. The hidden behavior equation checks initialization, bracketed steps and `memInt` trace agreement up to stuttering. The invariant proof tracks the request schema in busy buffer entries through all three actions and tuple stuttering, establishing the original `ISpec => []TypeInvariant` under the same premises. [Lean fixture](../../tests/semantics/tla-temporal-source/InstanceReplay.lean) |

## Tool and compatibility boundaries

| Boundary | Classification |
| --- | --- |
| TLC configuration, model values, `CounterExample`, tracing and printing | Intentional tool scope. The mathematical source path gives no engine, trace or configuration meaning to these features. Pure library operators, including those shipped in TLC, can still have missing mathematical contracts. |
| PlusCal translation, Toolbox behavior and alternate tool libraries | Intentional tooling scope. A generated `.tla` file can be tested against the source profiles. The pinned scalar Apalache adapter admits `:=` as same-sort equality. Other tool modules need their own registry and interpretation. [Scalar import profile](tla-elaborator.md#resolving-imports) |
| SANY file conventions and compatibility cases | Complete input and rejection of prelude text, the `--->` pragma and trailing units are deliberate parser policies. The documented grammar and level divergences remain reviewable compatibility cases. Supported syntax does not establish general SANY resolution or level parity. [Syntax comparisons](tla-parser.md#reference-differences-and-scope) · [Level comparisons](tla-expression-levels.md#scope-and-checks) |
| Finite execution | `Kernel.Bounded.mem_initials` and `mem_transitions` relate scalar Quint fixture enumeration to interpreted predicates over explicit candidate lists, including every ordered pair and separate raw and bracketed runs. The wider tagged interpretation can use infinite sets and classical choice. A finite executable fragment needs bounds, representations and an agreement theorem. [Bounded checks](tla-quint-import.md#bounded-checks-and-stuttering) |
| Reference language gaps | Missing mathematical operators, module/refinement semantics and proof forms remain open even when a tool comparison is unavailable or a source gate intentionally excludes the construct. Each backlog slice has a source or theorem acceptance test. |

## Dependency-ordered backlog

Each row describes a proposed regression and the evidence required to close
it. Dependencies refer to earlier rows. Independent rows can proceed in
parallel. Keep the source pins and profile premises in each regression.

| Order | Slice and dependency | Acceptance fixture or theorem |
| --- | --- | --- |
| 1 | Set algebra, products and CASE (§§16.1.4, 16.1.6, 16.1.9). Complete for the checked tagged collection profile. | Native source denotations check `\cap`, `\`, `\subseteq`, `SUBSET`, `UNION`, and the distinct flat and right-nested keys of `S \X T \X U` and `S \X (T \X U)`. [Fixture, laws and limitations](#row-1-set-algebra-products-and-case) |
| 2 | Standard numbers (§§16.1.11, 18.4) | Use pinned `Naturals` and `Integers` identities to lower `-(2^3) \div 3` and `(-8) % 3`. Prove quotient/remainder equations and specify the divisor guards. Extend the carrier for `Reals` and `ProtoReals`. Check `1.25 = 5 / 4` and `1.0 = 1` with exact decimal and compatible integer embeddings, then add real exponentiation and the stipulated `Infinity` cases. |
| 3 | Sequences and `STRING` (§§16.1.10, 18.1) | The direct `SelectSeq` profile proves the ordered filter equation, including `SelectSeq(<<1, 2, 1, 3>>, LAMBDA n : n = 1) = <<1, 1>>`, empty results and a resolved state-dependent predicate. Extend the pinned profile with `\o` and `SubSeq`. Define `STRING` using the chosen character repertoire and check an escaped literal and `""` against `Seq(Char)`. [SelectSeq](tla-sequences.md#selectseq) |
| 4 | FiniteSets, Bags and mathematical TLC helpers (§§14.7, 18.2–3). Use the remaining set laws from 1 where needed. | The FiniteSets gate proves `Cardinality({1, 1, 2}) = 2`, `Cardinality({}) = 0`, and `~IsFiniteSet(Nat)`. [FiniteSets gate](tla-finite-sets.md) The Bags gate proves that `SetToBag({1, 2}) (+) SetToBag({2})` counts `2` twice and has `BagCardinality` 3. [Bags gate](tla-bags.md) Test `@@` at a shared key and at keys found exclusively on each side, using the pinned TLC module identity. |
| 5 | Broader definitions and module scope (book §§16.1.5, 17.5.4–7, TLA+2 §§2–3) | Use the pinned `InnerModuleTest.tla` for nested export and visibility checks. Parse a minimal `LET I == INSTANCE M WITH c <- x IN I!Read` and prove capture of the host constant `x`. For recursion, reuse the predecessor certificate for a module-level indexed function and add `RECURSIVE Fact(_)`; prove a guarded recurrence and define the interpretation outside its justified domain. Add a mutual-recursion control when extending the admitted fragment. |
| 6 | Instantiated assumptions and theorem facts (book §17.5.5, TLA+2 §§5.2, 7.7). Build on checked INSTANCE replay. | Parse a module with `CONSTANT c`, `ASSUME NonZero == c # 0`, `THEOREM T == c # 0 BY NonZero` and a host `I == INSTANCE M WITH c <- d`. Check `I!T` under the substituted `d # 0`, reject unconditional reuse without that premise, and preserve the assumption and theorem origins across nested instances. |
| 7 | Modal substitution and remaining temporal operators (book §§8.8, 10.7, 16.2.3–4, TLA+2 §5.2). Build on instance replay and level summaries. | Parse a parameterized INSTANCE with an `ENABLED` body and a non-surjective state map. Prove target-space enabledness and give a negative control for testing pulled-back successors. Check a qualified operator actual with valid arity and level, then a non-Leibniz WITH rejection. Add replay equations for `\AA` and WF/SF. For `A \cdot B`, prove the shared intermediate-state equation. For `F -+-> G`, prove the §10.7 prefix-extension condition. |
| 8 | Memory invariant (book §§5.3, 5.7). Complete. | The Lean fixture proves the statement at the original `InternalMemory` unit 8. [Tagged premises and proof](tla-instance-denotation.md#temporal-formulas) |
| 9 | WriteThroughCache refinement (book §§5.6–8, 8.7). Complete under the tagged model premises. | The Lean fixture proves the original `Spec => LM!Spec` at unit 20 using the checked cache invariant, queue folds and Memory hiding equation. [Refinement proof and premises](tla-named-functions.md#writethroughcache-refinement) |
| 10 | RealTime and wider behavior properties (book chs. 8–10). Requires the real-number slice in 2 and modal substitution in 7. | Parse the book's Figure 9.2 `RTnow` and `RTBound` definitions. Prove that `RTnow` has unbounded clock values and that `RTBound`'s hidden timer enforces its minimum and maximum delay under the stated bounds. Then exercise a pinned or transcribed real-time clock spec. Machine closure and general auxiliary-variable existence remain separate theorem obligations. |
| 11 | Definition use, proof context and selectors (TLA+2 §§6, 7.2–3, 7.6). Leaf `DEF` is complete for the exact-certificate profile. | The parsed `Id(p) == p` and `THEOREM T == ASSUME H :: TRUE PROVE Id(TRUE) BY T!H DEF Id` certify. Without `DEF Id` they stay unresolved. Regressions cover a nonidentity definition, rule premises, nested hidden definitions, an operator argument, call-site actuals under a binder with the body's bound name, and missing, later, `LET`-local, formal, constant, statement and label `DEF` names. [Definition use](tla-proof-front-end.md#evidence) Next, add parsed `USE`/`HIDE` controls that exercise implicit usable facts and `ONLY`, and a parameterized label selection whose actuals stay in caller scope. Check that hidden facts fail at their use sites. |
| 12 | Structured proof rules (TLA+2 §§7.4–5, 8.2). Build on 11 and on 6 for proof-local INSTANCE. | Add parsed `SUFFICES ASSUME NEW x \in S PROVE P(x)` and a proof of `\E x \in S : P(x)` using `WITNESS`; require the domain premise and reject a witness like an out-of-scope `x`. Add small soundness cases for `PICK`, `TAKE`, `CASE`, `HAVE`, `@` and nested/boxed hypotheses. Use [ProofSteps.tla](../../tests/semantics/tla-parser/ProofSteps.tla) for shape coverage and small well-scoped modules for certification. |
| 13 | Temporal proof certificates and composed module obligations (TLA+2 §§7.7–8, 8.3). Build on 6, 7, 11 and 12. | Use the original BoundedQueue `QueueSafety` tree to extract initialization, bracket preservation and QED obligations. Preserve the unresolved `OMITTED` leaf in the intact fixture. A separate proof-complete variant should certify the same statement by a sound invariant rule and fail when preservation is missing. Then exercise a temporal citation to an instantiated theorem with all substituted premises. |
| 14 | Correspondence across the passes. Extend each profile as its denotation and rules land. | Prove that alpha-renaming a parsed binder preserves resolution and lowered satisfaction, starting with a LET under prime and a separately tested lexical hidden coordinate through INSTANCE. Then prove the pass-to-reference denotation theorem by construct for the admitted fragment. |

### Row 1 set algebra, products and CASE

The audit of main at `7c536e8d7578294b5eed52aaab76d01aeffbec77` confirmed
binary union in the original Memory source, CASE choice, fallback and
endpoint equations (including Sequences.Tail), and unary union and product
denotations in the original WriteThroughCache predicates. The earlier
collection examples already checked a flat product, a left-grouped product,
an invalid factor, and a product with a primed operand inside `UNION`.
[#5643](https://github.com/hiloopai/silmaril-lean/pull/5643) ·
[#5833](https://github.com/hiloopai/silmaril-lean/pull/5833) ·
[#5983](https://github.com/hiloopai/silmaril-lean/pull/5983) ·
[Collection examples](../../Silmaril/Logic/Temporal/TLA/DataElab/Collections/Examples.lean)

The set algebra fixture parses both complete modules, resolves the native
builtins, checks 18 constant-level definitions, one state-level definition
and the action-level `Step`, and lowers each through the collection
selectors with empty external level and denotation signatures. The kernel
checks the selected terms' scope and the denotation equations. The
intersection and difference laws quantify over arbitrary elements of the
tagged carrier. The subset comparison has exact TRUE and FALSE laws, with
an element witnessing failure of inclusion. Powerset membership requires a
tagged set included in the operand. The fixture includes literal empty-set
cases and the law `UNION (SUBSET S) = S`. The flat product excludes nested
pair keys and the nested product excludes flat triple keys.
`Step` uses the target assignment inside the
primed difference and powerset, and the source assignment on the other side.
Unicode `∩`, `⊆` and `×` lower to the same terms as their ASCII spellings.
[ASCII source](../../tests/semantics/tla-collection-binders/SetAlgebra.tla) ·
[Unicode source](../../tests/semantics/tla-collection-binders/SetAlgebraUnicode.tla) ·
[Lean fixture and axiom audit](../../tests/semantics/tla-collection-binders/SetAlgebra.lean)

The equations assume set-tagged operands under a fixed tagged policy.
`UNION` also requires every member of its operand to carry the set tag.
The new operators pass unrecognized operands to the caller's fixed
collection policy. Source admission is scoped to the collection fragment.
The source gate compares JavaCC syntax and SANY semantic operator levels
against the pinned revision above. General source adequacy and finite
execution for the tagged carrier remain open.
[Tagged set laws](../../Silmaril/Logic/Temporal/TLA/Data/Tagged/Thms.lean) ·
[Adapter equations and fallback](../../Silmaril/Logic/Temporal/TLA/DataElab/Collections/Tagged.lean) ·
[Reference §16.1.6](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=317)

## Reproducing the checks

```sh
lake build --wfail +Silmaril.Logic.Temporal.TLA.ProofFrontEnd.Examples
python3 -I tests/semantics/tla-parser/check.py --sany
python3 -I tests/semantics/tla-named-functions/check.py --sany
python3 -I tests/semantics/tla-collection-binders/check.py --sany
python3 -I tests/semantics/tla-temporal-source/check.py
python3 -I tests/semantics/tla-sequence-source/check.py
make tla-acp-source-check
```

The `--sany` runs need a JDK and Ant. The intact-source gates verify
fixture hashes and audit the stated Lean axiom closures. Scoped `make check`
runs the associated source gates for the relevant Lake targets. The additional
[SANY comparison for ACP_SB](tla-acp-sb-resolution.md) checks frontend levels.
