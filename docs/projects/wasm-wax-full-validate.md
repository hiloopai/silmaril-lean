# Wax full target: validation outside the certified core (T5)

This is track T5 of [Wax full lowering](wasm-wax-full-lowering.md). It validates the
constructs of the Wax 0.3.0 target that Silmaril's certified validator
(`Silmaril.Wasm.Validation.Check.validate?`) cannot represent:

- threads;
- wide arithmetic;
- stack switching;
- custom descriptors and exact types;
- custom page sizes and memory64 limits;
- proposal gating;
- the ordinary 3.0 instructions inside bodies that also use these proposals, through a
  module-level validator.

The reference is `src/lib-wasm/validation.ml` of
[ocsigen/wax `v0.3.0`](https://github.com/ocsigen/wax/tree/a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047)
(commit `a7cd5b177c3b0a4bfcc9b492e4cc2fca5a280047`), introduced in
[Wax: A User-Friendly Syntax for WebAssembly](https://tarides.com/blog/2026-11-26-wax/). The
negative fixtures come from the WebAssembly proposal test suites that upstream vendors under
`test/wasm-test-suite/core/`.

Every rule is stated as a `Prop`, with its own executable checker. A theorem proves that the
checker decides the `Prop`. Acceptance by the T1 encoder is never used as a validity criterion.
The one place the two are compared is the atomic opcode table, and there the comparison is
proved as a theorem.

## Modules

All modules live under `Silmaril/Wasm/Wax/Full/Compile/Validate/`. Their proofs are in
`Silmaril/Proofs/Wasm/Wax/Full/Compile/Validate/`.

### Rule building blocks

Each rule is a `Prop` or an explicit rule table, with a checker. A theorem proves that the
checker decides the rule.

| Module | Judgement | Checker | Theorem | Upstream |
| --- | --- | --- | --- | --- |
| `Features` | `Admits en ps`: every used `Target.Proposal` is enabled. The proposals used are those of the shared `Target.Proposals` (`exprProposals`, `Module.proposals`); none are restated here. | `admits`, `firstDisabled?` | `admits_iff`, `firstDisabled?_sound`, `admits_upstream_false` | `lib-utils/feature.ml`, `require_feature` |
| `Limits` | `MemLimitsOk`, `TableLimitsOk`, `BoundedBy` | `checkMemLimits`, `checkTableLimits` | `checkMemLimits_ok_iff`, `checkTableLimits_ok_iff` | `limits`, `max_memory_size`, `max_table_size` |
| `Atomic` | `AtomicExists`, `AtomicMemArgOk`, signatures | decidable instances | `atomicExists_iff_opcode`: agrees with T1's `Atomics.table` | `check_atomic_memarg`, `Atomics.signature` |
| `Instr` | `HasType C i (t₁, t₂)` for wide arithmetic, atomics, `atomic.fence` and all stack-switching instructions; `HandlerOk` for `on` clauses | `instrType?`, `check` | `instrType?_eq_some_iff`, `hasType_functional`, `check_{ok,invalid,outOfScope}_iff` | `Add128`…`Switch`, `check_resume_table` |
| `Types` | `RecGroupDescriptorsOk`, `ContDefOk`, `SuperExtOk`, `HeapTypeOk` | `check…` | one `_iff` per rule | rec-group descriptor checks, supertype loop |
| `Subtype` | `canonTable` (iso-recursive rec-group equivalence), `TypeEnv.{eqv, defSub, heapSub, refSub, valSub, topOf}` | — | `defSub_of_eqv`, `absSub_refl` | `types.ml` |

### Mixed bodies and whole modules

Only a module with `Module.proposals = []` can be projected to `Silmaril.Wasm.Module` and
validated by the certified Core validator through T7. Every other module mixes Core and
extension constructs in the same bodies. Its ordinary instructions are therefore checked
here, by rules that state 3.0 typing over the target syntax. Results are not routed
through T7.

| Module | Contents |
| --- | --- |
| `Plain` | `plainType?`, the rule table of every ordinary instruction whose type does not depend on the operand stack. It covers numeric operators and conversions, variables, memory (`memArgOk`), tables, calls, `ref.null`/`ref.func`/`ref.eq`/`ref.test`/`ref.cast`, structs (including `struct.new_desc*`), arrays, `i31`, and SIMD. SIMD operator existence (`vecBinExists`) is stated from the specification's instruction list and cross-checked against the T1 encoder in `ModuleTests`. |
| `Body` | `checkInstr`/`checkSeq`/`checkBody`: the specification's validation algorithm over structured syntax. It tracks a polymorphic stack after unreachable code, the labels, and local initialization. It covers blocks, `loop`, `if`, `try_table`, legacy `try`/`catch`/`catch_all`, every branch including `br_on_cast*` and `br_on_cast_desc_eq*`, `return_call*`, `throw*`, `select`, `ref.as_non_null`, the conversions, `ref.get_desc` (exactness follows the operand) and `ref.cast_desc_eq`. |
| `Module` | `moduleCtx` builds the context from the shared index layout (`Target.Layout`); `checkModule` validates the module. Types are checked first: references stay within or before their group, supertypes come earlier and match (3.0 `func`/`struct`/`array`, `cont`, descriptors), descriptor clauses hold, and `cont` wraps a function type. Then imports, functions, tables with initializers, memories, tags, globals (constant expressions over earlier immutable globals), element and data segments, exports, start, and every body. |
| `Check` | `TargetCheck.validate cd`: `checkModule` as a check for `Full.emit` (#7704). It fails closed on out-of-scope. |
| `Tests`, `ModuleTests` | Rule fixtures (spec-test cases), and whole mixed modules: <br>• the reference compiler's `module.wat` payload, accepted; <br>• `families.wat` as a module (stack switching, wide arithmetic, threads, descriptors, GC, both exception forms, SIMD, memory64, branch-hinted control), accepted; <br>• 21 rejected variants, each changing one thing, with the reason checked; <br>• local initialization; <br>• canonical type equivalence across rec groups; <br>• SIMD existence against the encoder; <br>• emission through the check. |

### Verdicts and theorem scope

`checkModule` and `checkBody` return one of three classes:

- **`outOfScope`**: some expression contains an instruction that the checker does not
  cover. This is decided syntactically, before any typing (`checkBody_outOfScope_iff`,
  `checkModule_outOfScope_iff`). Every constructor of `Target.BInstr` is covered today
  (`covered_all`), so the class is empty (`checkModule_ne_outOfScope`). It stays
  separate so that new syntax is never silently rejected.
- **`invalid msg`**: some rule fails.
- **`ok`**: `checkModule_ok_iff` characterizes this class. It means two things:
  - the custom-descriptors gate passes;
  - every check of `checkCovered` passes.

Proved about the body checker:

- An extension instruction's step is exactly its `HasType` type, applied to the stack
  with subtyping (`checkInstr_of_hasType`). If it has no type, the step fails
  (`checkInstr_of_not_hasType`).
- An ordinary instruction's step is its `plainType?` rule (`checkInstr_plain`).

**Not proved:** that `checkSeq`/`checkModule` are sound or complete with respect to a
declarative typing of sequences and modules, or the specification's. They are a
transcription of the specification's algorithm and are tested. Nor is `plainType?` proved
equal to the certified Core validator's typing on the common subset; that is T7's
theorem.

### Deliberate differences from upstream

- **Atomic operations that do not exist** (`i32.atomic.load32_u`) are invalid here.
  Upstream leaves them to its encoder.
- **Table limits** may not carry a page size or `shared`.
- **`*_desc` instructions** are gated on custom descriptors directly.
- **Errors.** Checkers stop at the first violated rule, and report one message.
- **`ref.func` declarations.** These come from globals, tables, element segments, data
  offsets and function exports. The reference compiler adds the declarations itself
  (`declare_refs.ml`), so a payload with an undeclared `ref.func` is invalid here.

## Declarative typing (follow-up to #7705)

`Decl` defines an inductive typing judgement that is independent of the checker. It does
not mention `checkSeq`, checker states or the polymorphic-stack algorithm.

* **`InstrT C ι i a b ι'`.** Instruction `i` consumes `a` and produces `b`, with the
  locals-initialization effect `ι → ι'`.
  - Fixed-type instructions take their type from the per-instruction tables (`HasType`,
    `plainType?`).
  - Stack-dependent, polymorphic and structured instructions (`block`, `loop`, `if`,
    `try_table`, legacy `try`) have their own rules, with type variables, as in the
    specification.
* **`SeqT`.** Composition with a frame and operand subsumption, where matching is the
  reflexive closure of `C.sub`.
* **`SeqOk`.** A block body, with result subsumption.
* **`BodyT`.** A function body.

How `Decl.Thms` relates checker acceptance to the judgement, from a reachable stack:

| Fragment | Result | Condition |
| --- | --- | --- |
| `fragF2`: fixed-type, `nop`, `drop`, `select`, `local.*`, `br_if`, `ref.is_null`, `ref.as_non_null`, closed under `block`, `loop`, `if`, `try_table` | sound (`checkSeq_sound_structured`) | none |
| `fragF2` | principal-result complete: accepted from any matching stack, and the result matches (`checkSeq_principal`) | `C.SubLaws` |
| `fragF2` | accepted ⇔ some declarative type (`checkSeq_ok_iff`) | `C.SubLaws` |
| `fragF0`: the fixed-type part | exact: same result (`checkSeq_iff`) | `C.sub` reflexive |

`C.SubLaws` asks five things of `C.sub`:
- it is reflexive;
- it is transitive;
- removing nullability is monotone;
- only references lie below a reference type;
- numeric and vector types have no proper subtypes.

The conditions cannot be dropped:
- `complete_needs_refl`: a typed sequence the checker rejects when `sub` is not reflexive;
- `exact_fails_F1`: `ref.as_non_null` gets a declarative supertype, while the checker
  returns the principal type. Completeness is therefore stated up to matching.

### Validity-scoped laws (`SubLaws`)

`TypeEnv.Wf` asks four things of a type environment:
- every type has a canonical class;
- supertypes are declared earlier;
- a supertype has the same kind;
- equivalent types have the same kind and equivalent supertypes (coherence).

`checkWf` decides it (`checkWf_iff`). Under `Wf`:
- defined-type subtyping is transitive (`defSub_trans`, through supertype chains transported
  along equivalence);
- heap-type and value matching are transitive (`heapSub_trans`, `valSub_trans`), with
  exact types, `cont`/`nocont` and the abstract hierarchies;
- a module context satisfies `SubLaws` (`moduleCtx_subLaws`);
- principal completeness holds on module contexts (`checkSeq_principal_module`).

**One change to #7705's code.** `moduleCtx` now uses the reflexive closure of `valSub`
(`TypeEnv.closure`). Matching is reflexive in the specification, while `valSub` alone is
reflexive only on in-range indices. No valid module depends on the difference, because its
type, local, block-type and immediate checks reject out-of-range indices. Every module
fixture keeps its verdict.

### Unreachable code and the bottom types (`DeclBot`)

WebAssembly 3.0 types unreachable code with a bottom value type. So
`unreachable; select; ref.is_null` is valid: `select` at the bottom type gives the bottom
type, which is below every reference type. The checker, upstream and the specification's
algorithm all accept it. `SeqT` has no bottom type and rejects it (`botSelect_not_seqT`).

`DeclBot` is the declarative judgement with bottom types:
- operand types are `Opd` (`val t`, `bot`, `botRef`);
- `InstrB` lifts every `InstrT` rule with operand matching;
- stack-polymorphic rules may produce any operand types;
- dedicated rules propagate bottom operands through `select`, `ref.as_non_null` and
  `br_on_null`;
- structured rules use `SeqOkB` bodies.

On `fragF3` the checker is **sound** for it:
- `checkSeq_finish_sound`: a block body accepted from a reachable stack is typed;
- `checkBody_sound`: an accepted function body is typed (`BodyB`).

`fragF3` is `fragF2` plus unreachable code, `unreachable`, `br`, `br_table`, `return`,
`return_call*`, `throw`, `throw_ref`, `br_on_null`, `br_on_non_null`, `br_on_cast*`,
`br_on_cast_desc_eq*`, `ref.cast_desc_eq`, `ref.get_desc`, `extern.convert_any`,
`any.convert_extern`, `try_table` and legacy `try` (handlers via `CatchesB`/`CatchAllB`),
closed under nesting. Every instruction of the binary target is therefore in `fragF3`,
except `hinted` wrappers, which are not payload syntax. `fragF3L_of_noHint` proves it: every
body without `hinted` nodes is in `fragF3`. So `checkBody_sound_noHint` and
`checkModule_bodies_noHint` give soundness with no fragment hypothesis, for every
hint-free body and every body of a hint-free payload. `br_on_non_null` on a bottom operand has its own rule
(`InstrB.brOnNonNullBot`): the label's last type only has to be a reference type.

For `br_table`, the proof shows that every listed label checks the same top operands
(`sTop`, padded with `bot` below a polymorphic stack's bottom). `InstrB.brTable` then
types those operands once, against every label. With bottom operands, labels of different
types can share them (a `DeclTests` example). For `try_table`, every catch clause the
checker accepts satisfies `CatchT` (`checkCatch_sound`), and conversely
(`checkCatch_complete`). The proof runs backwards: every operand-type stack
that the checker's result state stands for is reached from one its input state stands for.
A polymorphic state stands for any prefix below its operands.

### Module verdict and body judgements (`Link`)

`checkModule m cd = .ok` gives three things:
- `checkModule_wf`: the type environment is well formed;
- `checkModule_subLaws`: the context satisfies the subtyping laws;
- `checkModule_bodies`: every body in `fragF3` satisfies `BodyB` in its function's context.

To make the first one hold, `checkTypes` now ends with `checkWf`. Every theorem that
assumes `Wf` therefore holds for every accepted module. `checkWf` is meant never to reject
a module whose type definitions pass, because `canonTable` builds coherent classes. That
claim is proved: `checkTypes_eq_checkTypeDefs` (see below).

To make the proofs possible, `checkCovered` is split into `checkTypes`, `checkDecls` and
`checkCodes`, with the same checks in the same order.

**Obligations, stated as propositions** (`Validate/Obligations`,
`Validate/MetadataJoin`):
- `Task.typeDefsWf`: type definitions passing their checks imply `Wf`. **Proved**
  (`typeDefsWf_holds`), so the run-time `checkWf` never rejects
  (`checkTypes_eq_checkTypeDefs`).
  - Three fields (`typeDefs_wf_parts`): every type has a canonical class, supertypes are
    declared earlier, and supertypes have the same kind.
  - Coherence (`Task.canonCoherent`, `canonCoherent_holds`): equivalent types have the
    same kind and equivalent supertypes. The proof (`Proofs/…/Validate/Canon`) is an
    invariant of the `canonStep` fold: each placed group's key is stored at its class id,
    and its members carry that id and their positions. Equal classes thus mean the same key
    and position, so the subtypes agree once references are mapped to classes; earlier
    references map to their classes and same-group references to their positions.
  - `checkTypeDefs` and `canonTable` are structurally recursive
    (`checkGroups`/`checkMembers`/`checkTypeDef`, `canonStep`) to make these proofs
    possible. They make the same checks in the same order, and every fixture keeps its
    verdict.
- Proved: `Task.metadataReadback` (`metadataReadback`). The writer's bytes of an output with
  accepted metadata decode to `Norm.code` of its metadata. This is the byte-offset step. The
  remaining hypotheses are encoding bounds: `Fits.module`, `MetadataFits` (the `u32` call
  targets, target payload size and priorities) and the import-group bounds.

The conversions keep the operand's nullability. `InstrT.externConvertAny r` types
`[ref r] → [ref r.nullable extern]` for `r` below `(ref null any)`, which is the
specification's rule with the nullability variable instantiated. A bottom operand gives
a non-null result (`InstrB.externConvertAnyBot`, `anyConvertExternBot`), as the checker
does.

### The type section, declaratively (`TypeSection`)

`checkTypes_ok_iff` states `checkTypes gs = .ok () ↔ TypeSectionOk gs`. `TypeSectionOk`
reads the groups, names erased, in the environment `TypeEnv.ofGroups gs`: every member of
the group at `base` satisfies `TypeDefOk` (the type indices it mentions end with its group;
its supertype comes earlier, is defined and matches; `ContDefOk`; `SuperExtOk`), and every
group satisfies `RecGroupDescriptorsOk`. Two leaves are stated as `Bool`s:
- `coreSuperOk`, the Core 3.0 matching of `func`/`struct`/`array` types. `TypeDefOk` still
  uses the Boolean, but `CoreSuper.coreSuperOk_iff` (#9905) now characterizes it
  declaratively, as `CoreSuperOk` over the existing value subtyping `E.valSub`.
- `TypeEnv.defSub`, the subtyping of defined types itself.

The run-time `checkWf` drops out by `checkTypes_eq_checkTypeDefs`. The layers have their own statements
(`checkTypeDef_ok_iff`, `checkMembers_ok_iff`, `checkGroups_ok_iff`). `checkDecls` is
characterized separately (`DeclSection`, below). The module statements are unchanged.
`TypeSection/Tests` derives the judgement from the checker on a descriptor group, the
checker from a hand-proved judgement, and rejects a later supertype and a non-reciprocal
descriptor clause.

### The type section with declarative supertype matching (`TypeSectionCore`)

`TypeSectionCore` restates `TypeDefOk`, `GroupsOk` and `TypeSectionOk` as `TypeDefOkC`,
`GroupsOkC` and `TypeSectionOkC`. The only difference is `superMatch`, which uses the
declarative `CoreSuperOk` (#9905) in place of `coreSuperOk … = true`. The value and
defined-type subtypings `E.valSub` and `E.defSub` stay Boolean here (`TypeSectionDecl`
replaces them). `typeDefOk_iff_core`,
`groupsOk_iff_core` and `typeSectionOk_iff_core` prove the two versions equivalent, and
`checkTypes_ok_iff_core` gives `checkTypes gs = .ok () ↔ TypeSectionOkC gs`, with no fuel and
no side condition. `TypeSectionCore/Tests` derives `TypeSectionOkC` for a descriptor group and
for a struct subtype that adds a field (reading its supertype match as `CoreSuperOk`), and
refutes it for a dropped field and for an unrelated field type.

### Heap, value and defined-type subtyping, declaratively (`SubtypeDecl`)

`absSub_iff` proves that the abstract heap-type table `absSub` decides `AbsSub`: the
specification's direct edges, closed under reflexivity and transitivity. It holds for all heap
types, with no premise. For defined types, `defSub_iff_of_descends` gives
`E.defSub x y = true ↔ ∃ z, Up E x z ∧ E.eqv z y = true`, the declared-supertype traversal
(`SubLaws`' `Up`: reflexivity and declared-edge extension, no explicit transitivity
constructor, no intermediate equivalence substitution) to a type the checker's `eqv` relates
to `y`. Its premise `Descends E x` is
scoped to the chain from `x`: every declared parent is smaller. It is sufficient.
`descends_of_checkTypes` shows a passing `checkTypes gs` gives it for every type of
`TypeEnv.ofGroups gs`. It cannot be dropped in general: `SubtypeDecl/Tests` takes a type
section with an increasing chain, which `checkTypes` rejects, and shows in its environment
that the path exists while `defSub` is `false` (kernel-checked). This does not show the
premise is necessary for every `x` and `y`.

`HeapSub E a b` has one constructor per arm of `heapSub`: abstract types by `AbsSub`;
`type x`/`exact x` to `type y` by the path above; `exact x` to `exact y` by `eqv`; a declared
defined type to an abstract type its kind (`compHeap`) is below; an abstract type to a
declared `type y`/`exact y` whose hierarchy's bottom (`compBottom`) it is. `type x` never
matches `exact y`. `RefSub` adds nullability, and `ValSub` relates each numeric or vector
type to itself and references by `RefSub`. `heapSub_sound` needs no premise; `heapSub_iff`,
`refSub_iff` and `valSub_iff` need `Descends` only for a defined type on the left
(`HeapDescends`, `ValDescends`), and `heapSub_iff_of_checkTypes`/`valSub_iff_of_checkTypes`
discharge it for a passing type section. Transitivity stays `SubLaws`'.

### The type section, with no Boolean subtyping (`TypeSectionDecl`)

`TypeSectionDecl` restates `TypeSectionCore`'s judgements with both remaining Boolean
subtypings replaced: `ValSub` for `E.valSub` (in `FieldSubOkD`, `CoreSuperOkD`), and
`DefSubD E x y := ∃ z, Up E x z ∧ E.eqv z y = true` for `E.defSub` (in `ClauseSubD`,
`SuperExtOkD`). `TypeDefOkD`, `GroupsOkD` and `TypeSectionOkD` are otherwise field for field
`TypeSectionOkC`'s. `checkTypes_ok_iff_decl` gives `checkTypes gs = .ok () ↔ TypeSectionOkD gs`
for every type section, with no premise and no fuel: the forward direction gets `Descends`
from `descends_of_checkTypes`; the backward one from `superLt_of_typeSectionOkD`, which reads
it off the judgement's own `superBefore` fields (`descends_of_superLt`). `E.eqv`, the checker's
canonical-class test, is kept as written: this is not an independent specification of
recursive type equivalence, and it covers type-section acceptance only, not full module
validation. `TypeSectionDecl/Tests` accepts an immutable
covariant field and rejects the same field mutable, and accepts a continuation subtype over a
function subtype (reading its `cont` rule as `DefSubD`) and rejects it over an unrelated one.

### Declarations, declaratively (`DeclSection`)

`DeclSection.Defs` gives judgements for the declaration check `checkDecls`, and
`DeclSection.Thms` proves that the checker decides them:

* `ConstOk C rs e`: every instruction of `e` is a constant instruction (`constInstr`), every
  `global.get x` in `e` names a global of `C` that is immutable, and `e` is
  `BodyB`-typed with no locals and result type `rs`. `checkConst_ok_iff`: in a context
  satisfying `SubLaws`, `RefUp`, `NullLaws` and `DescLaws`, `checkConst C rs e = .ok ()`
  exactly when `ConstOk C rs e`. Constant instructions are in `fragF3`
  (`fragF3L_of_const`), so `CompleteTry`'s `checkBody_ok_iff_bodyB` applies.
* `ImportOk C d`, with `checkImport_ok_iff`.
* `TableOk`, `GlobalOk`, `ElemOk` and `DataOk` for one definition each, and `DeclsOk m C`
  with one field per loop of `checkDecls`: imports, function types, the code count,
  tables (initializer `ConstOk`, or nullable without one), memories, tags, globals (each
  initializer sees the imported globals and the defined globals before it), element
  segments, data segments, exports in range, distinct export names and the start
  function's signature.
* `checkDecls_ok_iff_of_laws`: in a lawful context, `checkDecls m C = .ok ()` exactly when
  `DeclsOk m C`. Restricting a context's globals keeps the laws (`subLaws_globals` and
  siblings). `checkDecls_ok_iff`: for a module context, the laws follow from
  `checkTypes m.types = .ok ()`, the only hypothesis.

The limits leaves are the judgements `TableLimitsOk` and `MemLimitsOk`. These leaves are
stated as Boolean functions of the context, as their definitions give them, with no
propositional counterpart in this module: `constInstr` (a syntactic class of instructions),
`C.valOk` and `C.heapOk` (type indices in range), `(C.funcType? t).isSome` (`t` defines a
function type) and `C.sub` (subtyping). The type section (`checkTypes`) is characterized
separately (`TypeSection`, above). The module theorems are unchanged: they still state
`checkTypes` and `checkDecls` as executable conditions. `DeclSection/Tests` derives
`DeclsOk` for a module with an imported global, a table with an initializer, a memory, a
global whose initializer reads the import, active element and data segments, exports and
a start function. It proves two `ConstOk` facts by hand, with their `BodyB` derivations, and
obtains the checker's acceptance from them. Two negative controls are not `DeclsOk`: a
global initializer that reads a mutable import, and duplicate export names.

### The module verdict over the declarative sections (`ModuleDecl`)

`checkModule_ok_iff_decl_noHint` restates `CompleteTry`'s module equivalence with the two
executable conjuncts replaced by their judgements: `checkModule m cd = .ok` holds exactly
when the proposal gate passes, `TypeSectionOkD m.types` (the type section with no Boolean
subtyping, `TypeSectionDecl`; `E.eqv` is still the production canonical-class test),
`DeclsOk m (moduleCtx m cd)`, and every body is `CodeTypedB`. Its one hypothesis is that the bodies are hint-free. The same
holds for detached bodies (`checkModule_ok_iff_decl_detached`), for the metadata-erased
payload of any module with no hypothesis (`checkModule_eraseMetadata_ok_iff_decl`), and
for the payload of an output that `checkMetadata` accepts
(`checkModule_ok_iff_decl_of_checkMetadata`), and for the payload of any text-resolver
output (`checkModule_ok_iff_decl_of_resolve`, from `ProducerDetached`'s
`resolve_payload_detached`) or binary-decoder output (`checkModule_ok_iff_decl_of_decode`, in the sibling header
`ModuleDeclDecode`, from `DecodedDetached`'s `decodeModule_payload_detached`). There is no further fragment
condition, no fuel and no size bound. The producer forms rest only on the producers'
detached bodies: they claim nothing about metadata acceptance or decoding completeness. `ModuleDecl/Tests` reads `TypeSectionOkD` and `DeclsOk` off the verdict of a
small module, and refutes the declarative side for duplicate export names.

### Iso-recursive type equality, declaratively (`CanonDecl`)

`E.eqv` decides type equivalence by comparing the canonical classes that `canonTable`
assigns. `CanonDecl` gives it a specification that does not mention `canonTable`, `eqv`
or canonical keys. `TypeEq gs x y` (`CanonDecl.Defs`) holds when `x` and `y` sit at the same
position of two recursion groups of `gs` with the same size, and the groups' members are
pairwise structurally equal (`SubRel`). Inside that comparison, a reference to an earlier
group must be `TypeEq` to the matching reference, and a reference into the group itself
must be at the same relative position. The definition is well-founded on `x`, with no fuel.

- `eqv_iff_typeEq`: `(TypeEnv.ofGroups gs).eqv x y = true ↔ TypeEq gs x y` for every `x`
  and `y`, given `RefsInScope gs`: every reference points before the end of its own group.
  Out of range, both sides are false.
- `refsInScope_of_checkTypes` discharges that premise for any section `checkTypes`
  accepts, and `eqv_iff_typeEq_of_checkTypes` combines the two.

The proof reads `canonTable`'s invariant through the restated header `Canon.Thms`
(`canonTable_size`, `canonTable_group`, `canonTable_locate`). Those facts only associate each
group with some stored key. Completeness also needs stored keys to be distinct, which does
not follow from them; `CanonDecl` proves it separately from `canonStep`.

`CanonDecl/Tests` covers:
- equal groups under different names;
- groups that differ in a field;
- unequal positions;
- unequal group sizes;
- references to equivalent and to inequivalent earlier groups;
- a self-reference;
- two size-2 mutually recursive groups (equal at matching positions), and a size-2 group
  whose members refer to themselves instead (not equal);
- an index past the end of the section (not equal, even to itself).

This specifies `E.eqv`; the type-section and module judgements above still state
equivalence through `E.eqv`, and no statement there changes.

### Module completeness on reachable structured code (`Complete`)

On `fragF2`, the module verdict is characterized by the declarative judgement `BodyT`, which
has no bottom type. `fragF2` is code without unreachable code or stack-polymorphic
instructions: fixed-type instructions (including `call` and `call_ref`), `local.*`, `select`,
`br_if`, closed under `block`, `loop`, `if` and `try_table`, in any number of functions.
- `checkBody_complete`: a `BodyT`-typed body is accepted under `Ctx.SubLaws`.
- `checkBody_bodyT`: an accepted `fragF2` body is `BodyT`-typed.
- `checkModule_of_bodyT`: the proposal gate, `checkTypes` and `checkDecls` passing, together
  with every body `CodeTyped` (declared function type, valid locals, `BodyT`), give
  `checkModule m cd = .ok`. The subtyping laws come from `checkTypes` (`moduleCtx_subLaws`).
- `checkModule_ok_iff_bodyT`: when every body is in `fragF2`, that condition is exactly
  acceptance.

The proofs are structural, with no fuel and no size or depth bound. `Complete/Tests` derives
the verdict of a two-function module, in which a `call` sits inside `if` and `block`, from
explicit `BodyT` derivations.

### Bodies ending in a terminator (`CompleteTail`)

`fragF2T` is the syntactic fragment `fragF2` widened by one terminator (`unreachable`, `br`,
`return`, `throw`, `throw_ref`) at the end of a sequence. After it the stack is polymorphic,
and a body's final operand types may be bottom operands. On `fragF2T`:
- `checkBody_completeB`: a `BodyB`-typed body is accepted under `Ctx.SubLaws`. On `fragF2`
  from a reachable stack, `BodyB` derivations are `SeqT` derivations (`seqB_val`). A
  terminator is accepted from a matching stack, and `finish` accepts the polymorphic stack
  it leaves against any results (`finish_kill`).
- `checkModule_ok_iff_bodyB`: when every body is in `fragF2T`, acceptance is exactly the
  proposal gate, `checkTypes` and `checkDecls` passing, and every body `CodeTypedB`
  (`BodyB` in its function's context). Soundness is `checkBody_sound`, via
  `fragF3L_of_fragF2T`.

These proofs are structural too, with no fuel and no size bound. `CompleteTail/Tests`
derives the verdict of a module with `local.get 0; return` and `unreachable` bodies from
explicit `BodyB` derivations.

### Terminators nested in blocks (`CompleteNest`)

`fragNT` widens `fragF2T`: every `block`, `loop`, `if` arm and `try_table` body may also end
in a terminator, at any depth. A structured instruction whose body ends in a terminator
still yields its declared results on a reachable stack. On `fragNT`:
- `checkBody_completeN`: a `BodyB`-typed body is accepted under `Ctx.SubLaws`. One mutual
  structural induction over instructions and sequences shows that the checker ends a
  sequence either on a reachable stack matching value results or on a polymorphic stack.
  `finish` accepts both.
- `checkModule_ok_iff_bodyN`: when every body is in `fragNT`, acceptance is exactly the
  proposal gate, `checkTypes` and `checkDecls` passing, and every body `CodeTypedB`.
  Soundness is `checkBody_sound`, via `fragF3L_of_fragNT`. `fragNT_of_fragF2T` gives the
  inclusion of the previous fragment.

There is no fuel and no size or depth bound. `CompleteNest/Tests` derives the verdict of a
module whose bodies end blocks with `return` and `unreachable`.

### Dead code after terminators (`CompleteDead`)

`fragDL` is `fragF2` plus the terminators at any position and nesting depth, including dead
code after them, where the checker's stack is polymorphic and bottom operands flow into later
instructions (for example `unreachable; select; ref.is_null`). On `fragDL`:
- `checkBody_completeD`: a `BodyB`-typed body is accepted under `Ctx.SubLaws` and
  `Ctx.RefUp` (only reference types are above reference types; `moduleCtx_refUp`). The
  proof relates the checker's state to the declarative operand types: the checker's operands
  are pointwise at least as precise, and extra operand types are allowed only below a
  polymorphic stack. Every `fragDL` instruction and sequence preserves the relation, by one
  mutual structural induction.
- `checkModule_ok_iff_bodyD`: when every body is in `fragDL`, acceptance is exactly the
  proposal gate, `checkTypes` and `checkDecls` passing, and every body `CodeTypedB`.
  Soundness is `checkBody_sound`, via `fragF3L_of_fragDL`. `fragDL_of_fragNT` gives the
  inclusion of the previous fragment.

There is no fuel and no size or depth bound. `CompleteDead/Tests` derives the verdict of a
module with the bodies `unreachable; select; ref.is_null` and
`local.get 0; return; drop; local.get 0`.

### `br_table` and tail calls (`CompletePoly`)

`fragPL` is `fragDL` plus `br_table`, `return_call`, `return_call_ref` and
`return_call_indirect`, anywhere, dead code included. The proof abstracts `CompleteDead`'s
induction over its flat steps: for any predicate `p` whose instructions preserve the state
relation, the closure `fragC p` under `block`, `loop`, `if` and `try_table` is complete
(`checkBody_completeC`, proofs). `br_table` is accepted when its operands match every
label; for its `InstrT` rule, the operands match the shared label type `L` and so, by
subtyping, every target label. The tail calls are accepted when the operands match the
callee's parameters.
- `checkBody_completeP`: a `BodyB`-typed `fragPL` body is accepted under `Ctx.SubLaws` and
  `Ctx.RefUp`.
- `checkModule_ok_iff_bodyP`: the module-level equivalence on `fragPL`, with soundness via
  `fragF3L_of_fragPL`. `fragPL_of_fragDL` gives the inclusion of the previous fragment.

As before, `checkTypes` and `checkDecls` stay executable checks; these results are about
body acceptance only. `CompletePoly/Tests` derives the verdict of a module with the bodies
`local.get 0; local.get 0; br_table 0` and `unreachable; return_call 0`.

### `br_on_null` and `br_on_non_null` (`CompleteBrNull`)

`fragBL` is `fragPL` plus `br_on_null` and `br_on_non_null`, anywhere, dead code included.
Both are covered for their `InstrT` rules and their bottom rules (`brOnNullBot`,
`brOnNonNullBot`): on a bottom operand the checker pops no reference and pushes the bottom
reference type, or skips the label test. `checkBody_completeBL` and
`checkModule_ok_iff_bodyBL` are the body and module statements, and `fragBL_of_fragPL` and
`fragF3L_of_fragBL` give the fragment inclusions, through generic monotonicity lemmas for
`fragC`. The state relation (`OLe`, `Rel`) and the step interface (`StepRel`, `FlatOk`)
are exposed so that each follow-up only proves its own steps. As before, this is body
acceptance only; `checkTypes` and `checkDecls` stay executable checks.
`CompleteBrNull/Tests` derives the verdict of a module with the bodies
`unreachable; br_on_null 0; drop` and `unreachable; br_on_non_null 0; unreachable`.

### The extern/any conversions (`CompleteConv`)

`fragVL` is `fragBL` plus `extern.convert_any` and `any.convert_extern`, anywhere, dead
code included. The conversions keep their operand's nullability, so the proof also uses
`Ctx.NullLaws` (a nullable reference type is only below nullable ones; the non-null
`extern` and `any` references are below their nullable versions), proved for module
contexts (`moduleCtx_nullLaws`). `CompletePoly`'s closure now carries a context invariant
kept when the labels change (`checkBody_completeCP`); the earlier statements are its
instances. `checkBody_completeVL` and `checkModule_ok_iff_bodyVL` are the body and module
statements. As before, this is body acceptance only; `checkTypes` and `checkDecls` stay
executable checks. `CompleteConv/Tests` derives the verdict of a module with both
conversions (`InstrT` and bottom rules) and a reachable `br_on_null` by its `InstrT` rule.

### Annotated casts (`CompleteCast`)

`fragKL` is `fragVL` plus `br_on_cast`, `br_on_cast_fail`, `br_on_cast_desc_eq`,
`br_on_cast_desc_eq_fail` and `ref.cast_desc_eq`, anywhere, dead code included. Their
annotations fix the operand and result types, so one lemma (`brCast_rel`) covers the four
branching casts, on typed and bottom operands. `checkBody_completeKL` and
`checkModule_ok_iff_bodyKL` are the body and module statements, under the same laws as
`CompleteConv`. As before, this is body acceptance only; `checkTypes` and `checkDecls` stay
executable checks. `CompleteCast/Tests` derives the verdict of a module with reachable
`br_on_cast` and `br_on_cast_fail` and a dead `br_on_cast`; the descriptor variants are
proved but not tested on a concrete module.

### `ref.get_desc` (`CompleteDesc`)

`fragGL` is `fragKL` plus `ref.get_desc`, anywhere, dead code included. The checker infers
the descriptor's exactness from the operand, so it may push `(ref (exact d))` where a
derivation chose `(ref d)`. The proof therefore uses `Ctx.DescLaws`: an exact type is below
the inexact one, and descriptor indices are type indices. `moduleCtx_descLaws` proves both
for module contexts once `checkTypes` passes: the first by reflexivity of the canonical
classes, the second from the descriptor clauses. `checkBody_completeGL` and
`checkModule_ok_iff_bodyGL` are the body and module statements. At module level the context
laws are discharged; the fragment hypothesis and the proposal gate, `checkTypes` and
`checkDecls` remain. As before, this is body acceptance only. `CompleteDesc/Tests` is a
descriptor fixture: a module with a described struct and its descriptor, and
`ref.get_desc` on an inexact operand, an exact operand and a `bot` operand.

### Legacy `try` and the whole fragment (`CompleteTry`)

`fragC` (`CompletePoly`) now descends into legacy `try`: its body, each `catch` handler
(from the tag's parameters) and the `catch_all` (from an empty stack). Every fragment built
with `fragC` gains legacy `try`; the existing statements keep their names and become
stronger. `fragGL` then equals the soundness fragment `fragF3` (`fragGL_iff_fragF3L`),
which contains every hint-free body (`fragF3L_of_noHint`). So:

* `checkBody_ok_iff_bodyB`: on `fragF3`, in a context satisfying `SubLaws`, `RefUp`,
  `NullLaws` and `DescLaws`, the checker accepts a body exactly when it is `BodyB`-typed.
* `checkModule_ok_iff_bodyB_noHint`: for every module with hint-free bodies, the verdict is
  `.ok` exactly when the proposal gate, `checkTypes` and `checkDecls` pass and every body
  is `CodeTypedB`.

This is **full instruction-body coverage**. It is not completeness of the type and
declaration checks: `checkTypes` and `checkDecls` remain executable conditions, without a
declarative characterization here. Bodies with `hinted` wrappers are outside `fragF3`.
`CompleteTry/Tests` derives the verdict of a module with a legacy `try` that has a `catch`
and a `catch_all`, and one with dead code in the `try` body.

### Detached payloads (`HintFree`)

Payload bodies are stored after `detachHints`, which moves every `hinted` wrapper into the
code metadata (the text resolver and the binary decoder both do this). `detachHints_noHint`
and `eraseHints_noHint` show those bodies are hint-free, so `CompleteTry`'s module
equivalence applies: `checkModule_ok_iff_bodyB_detached` takes "every body is a detached
body" as its hypothesis, and `checkModule_eraseMetadata_ok_iff` holds for the
metadata-erased payload of any module, with no hypothesis. For checked outputs,
`checkModule_ok_iff_bodyB_of_checkMetadata` needs only `checkMetadata o = .ok ()`, which
rejects hinted payload bodies (`payload_noHint_of_checkMetadata`). `checkTypes` and
`checkDecls` stay executable conditions. The detached-body hypothesis is
discharged for the text resolver in `ProducerDetached` and for the binary decoder in
`DecodedDetached` (both below). `HintFree/Tests` validates the erased view of a
module with a branch hint, and the same payload as a checked output with the hint in its
metadata, from a `BodyB` derivation.

### Resolved payloads (`ProducerDetached`)

`resolve_payload_detached` shows that for every options value and every input that
`Resolve.module_` accepts, each payload body is `(detachHints b).1`: the resolver's code
loop is the only writer of `code`, and the proof carries that invariant through the loop
(`forIn`) and the binds after it. `checkModule_ok_iff_bodyB_of_resolve` is then the module
equivalence for a resolved payload, with no hypothesis beyond the resolver's success. The
resolver is unchanged, and there is no fuel or size bound. `checkTypes` and `checkDecls`
stay executable conditions on its right. The binary decoder is covered separately, in
`DecodedDetached`.
`ProducerDetached/Tests` runs a source with `#[unlikely]` on an `if` through the
production parser, lowering and resolver. The hint is in the code metadata, the payload
body is hint-free, and the payload validates.

### Decoded payloads (`DecodedDetached`)

`decodeModule_payload_detached` shows that for every byte string that
`Binary.Decode.decodeModule` accepts, each payload body is `(detachHints b).1`.
`decodeBodies` is the only writer of the payload's `code`, and `decodeBodies_detached`
carries that invariant through its loop (`forIn`). `checkModule_ok_iff_bodyB_of_decode` is
then the module equivalence for a decoded payload, with no hypothesis beyond the decoder's
success. The decoder is unchanged, and there is no fuel or size bound. `checkTypes` and
`checkDecls` stay executable conditions on its right. `DecodedDetached/Tests` compiles a
source with `#[unlikely]` on an `if` to bytes through the production pipeline and decodes
them. The hint is in the decoded code metadata, the payload body is hint-free, and the
payload validates.

## Metadata, separate from validity

`Metadata.checkMetadata` checks `Target.Metadata` against the payload, with upstream's
`check_hints` rules:
- branch hints go on conditional branches;
- instruction frequencies go on calls or control instructions, and fit a byte;
- call targets go on indirect calls, name existing functions, and add up to at most 100%.

It also keeps hints structurally lossless:
- payload bodies carry no `hinted` nodes;
- hint ordinals are distinct and within the body;
- metadata entries name existing functions, at most once.

`checkMetadata_lossless` proves what acceptance guarantees. For every entry, `attachHints`
succeeds, and `detachHints` gives back the hint-free body and exactly the same
`(ordinal, hint)` pairs. This is the ordinal convention of `Target.Walk` and `Target.Join`.
`MetadataJoin.checkMetadata_exact` composes this with the decoder's join (#7927,
`detach_attach`). For an accepted entry whose hints are sorted by ordinal, which is the
order of `detachHints` and of the decoder's `Norm.code`, detaching the attached body gives
back exactly the body and the hint list. `MetadataJoin` is a separate module, so the
validator does not import the decoder.

`checkMetadata_bytes` takes this down to bytes, one function at a time, using the
decoder's `detach_exprOf_attachHints` (#7945). For an accepted, sorted entry whose body
fits the writer, attaching, encoding, reading back with the writer's hint table, and
detaching returns exactly the body and the hints. A hint table read back from the
`metadata.code.*` sections equals the writer's only up to permutation, so the
module-level step is `Task.metadataReadback`. `metadataReadback` proves it from the decoder's
`decodeModule_outputBytes_code`. `checkMetadata` supplies the code-metadata premises, and
writer invariance under dropping empty hint records (`outputBytes_dropEmptyHints`) removes
the need for a non-empty-record premise.

`checkOutput` returns the validity verdict and the metadata verdict side by side.
`checkOutput_validity_metadata` and `checkOutput_validity_encoding` prove that neither the
metadata nor the encoding choices affect validity.

## Decode, then check (`Compose`)

`decodeCheck bytes cd` is the agreed input pipeline (#7705 discussion, decoder #7762). It
returns one of two things:

- `.error e`: the bytes are malformed or outside the target syntax, as reported by
  `Binary.Decode.decodeModule` with an offset. Validity is not reached
  (`decodeCheck_error_iff`).
- `.ok r`: the bytes decode, with three separate parts:
  - `r.decoded`;
  - `r.validity`: `checkModule` on the payload only (`decodeCheck_validity`);
  - `r.metadata`: `checkMetadata` on the decoded output (`decodeCheck_metadata`).

`decodeValid` accepts only bytes that decode, are valid and carry well-formed metadata
(`decodeValid_ok`).

`checkDecoded d cd` gives the same three verdicts for a module that has already been
decoded, so the decompiler, the conformance harness and readback theorems don't decode
twice. `decodeCheck` is defined from it (`decodeCheck_eq`):
`decodeCheck b cd = (decodeModule b).map (checkDecoded · cd)`.

### On the writer's own bytes (`ComposeReadback`)

`decodeCheck_outputBytes` composes `decodeCheck` with the decoder's module readback
(`decodeModule_outputBytes`, #7955). No readback is re-proved. Take an output with no
metadata, every import written alone, and a payload satisfying `Fits.module`. Its bytes
decode, `decodeCheck` validates the original payload with type names erased, and the
decoded metadata is empty.

**Name independence is proved.** Parameter, field and type names are erased wherever the
validator reads the type section (`eraseRec`, in `TypeEnv.ofGroups` and `checkTypes`), and
the proposals a module uses do not depend on them. So `checkModule_eraseTypes` holds:
erasing every binder name leaves the verdict unchanged. The decoder's `Norm.recType` is
exactly `eraseRec` (`norm_recType_eq`), and its normalization does nothing beyond name
erasure. `decodeCheck_outputBytes_payload` therefore gives the direct equality: on the
metadata-free, ungrouped profile, the verdict on the writer's bytes **is** the verdict on
the original payload. `ComposeReadbackTests` keeps a named-type regression check. The same tests run write → decode → check on that module with its metadata: the
validity and metadata verdicts are `ok`, and the decoded hints equal the fixture's.

## Checked differential against certified Core (`CoreDiff`)

**Profile.** The comparison is made only on the common profile: target modules that
`Bridge.toCoreModule` projects to Core 3.0 + SIMD. There it compares
`checkModule t (cd := false)` with the certified `Validation.validate?` on the projection
(`Bridge.validateCore?`).

`coreDiff` puts each module in exactly one class. `CoreDiff.Thms` proves what each class
means: `coreDiff_excluded_iff`, `coreDiff_agreeValid` (which includes Core
`ModuleValid`), and `coreDiff_agreeInvalid`.

| Class | Meaning | Claimed |
| --- | --- | --- |
| `excluded r` | Off the profile; the bridge gives the reason | nothing |
| `unsupported` | On the profile, T5 out of scope | nothing |
| `agreeValid` / `agreeInvalid` | Same answer on the profile | that answer, for that module |
| `disagree` | Different answers | a defect |

**Evidence** (`CoreDiffTests`; every count is pinned by `#guard`):

| Corpus | Malformed | Excluded | Unsupported | agreeValid | agreeInvalid | disagree |
| --- | --- | --- | --- | --- | --- | --- |
| Decompilation conformance corpus (118) | 8 | 16 | 0 | 92 | 2 | 0 |
| Synthetic reachable/unreachable boundary bodies (35) | 0 | 0 | 0 | 19 | 16 | 0 |

- **The 16 excluded modules** fall into four groups:
  - legacy exceptions: 2;
  - threads: 4;
  - custom page sizes: 1;
  - wide arithmetic: 1;
  - stack switching: 8.

  T5 validates all of them. That verdict is recorded on its own and is not compared with
  Core.
- **The 8 malformed modules** are the decoder's rejects:
  - wrong version, count mismatch, non-UTF-8 name, over-long LEB128, section overrun and
    unknown section;
  - legacy `delegate` and `rethrow`.
- **The 2 `agreeInvalid` corpus modules** are `type_mismatch` and `local_out_of_range`.

**No equivalence theorem** relates `checkModule` and `validate?`, on the profile or off
it. Agreement is tested, not proved.

## Gap table

Legend: ✓ checked here, with a decision theorem for building blocks; ◐ partial; ✗ not
yet; → delegated.

| Rule | State | Notes |
| --- | --- | --- |
| Wide arithmetic, atomics, shared memory, custom page sizes, memory64/table64 bounds | ✓ | |
| Stack switching: `cont` definitions, all instructions, `on` handlers | ✓ | |
| Custom descriptors: clauses, supertype agreement, exact heap types, `struct.new_desc*`, `ref.get_desc`, `ref.cast_desc_eq`, `br_on_cast_desc_eq*`, exact allocation and `ref.func` | ✓ | |
| `br_on_cast` relaxation under custom descriptors (same hierarchy) | ✓ | `Ctx.castOk` |
| Iso-recursive type equivalence and subtyping | ✓ | `canonTable` relies on `typeRefsOk`, which `checkTypes` checks first. `eqv` equals the declarative `TypeEq` (`CanonDecl`). |
| Ordinary 3.0 instructions inside extended bodies | ✓ | `Plain` and `Body`; not proved equal to the Core validator (→ T7). |
| Operand stack, labels, unreachable code, local initialization | ✓ | Algorithmic; no declarative soundness theorem yet. |
| Legacy `try`/`catch`/`catch_all` | ✓ | `rethrow` and `delegate` are not in the target syntax. |
| Constant expressions | ✓ | Extended constants, GC allocation, conversions, immutable earlier globals. |
| Module structure: imports, tables, globals, segments, exports, start | ✓ | Decided `DeclsOk` (`DeclSection`). |
| Declarative typing of sequences, with soundness and completeness of `checkSeq` | ◐ | Structured code, including `try_table`: sound and principal-complete. With unreachable code and the bottom types, including `br_table`: sound, linked to `checkModule`. Module verdict characterized by `BodyT` on `fragF2` (`checkModule_ok_iff_bodyT`) and by `BodyB` on `fragF2T`, which allows a final terminator (`checkModule_ok_iff_bodyB`). Completeness on unreachable code and legacy `try` are next. |
| Agreement with `Validation.Check.validate?` on the common profile | ◐ | Checked differential (`CoreDiff`), with 0 disagreements on 140 modules; no theorem. |
| `metadata.code.*` hints (placement, `call_targets` ≤ 100 %, ordinals) | ✓ | `checkMetadata`, kept separate from validity. |
| Implementation limits (counts and sizes) | ✗ | |

## Integration prerequisites

- **Stack.** This track is stacked on #7704, which is stacked on #7691. It uses:
  - the target syntax (#7691);
  - the module shape, `Target.Layout`, `Target.Proposals`, `Target.Walk` and
    `TargetCheck`/`emit` (#7704).

  It merges after both.
- **T7.** Bridging proposal-free modules to `Silmaril.Wasm.Module` gives the certified
  verdict there. A theorem relating `checkModule` to `validate?` on that subset would
  justify using either.
- **Decompiler (#7689).** Once the decoder produces `Target.Module`, `checkModule` (with
  its exact verdict classes) and `Module.proposals` serve the input stage for modules
  beyond Core.

## Checks

```sh
lake build --wfail Silmaril.Wasm.Wax.Full.Compile.Validate.Module.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Check.Defs \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Subtype.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Features.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Limits.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Atomic.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Types.Thms \
  Silmaril.Wasm.Wax.Full.Compile.Validate.Tests \
  Silmaril.Wasm.Wax.Full.Compile.Validate.ModuleTests
```
