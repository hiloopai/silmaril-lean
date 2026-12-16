# Neel Krishnaswami’s compiled SSA institutions

**Neel Krishnaswami** wrote the typed calculus, relational model and
soundness proofs in *ssa-v2*. The [attribution and permission notice][notice]
records the source revision `80df7eaef18731316a51ccf036a32b6eb662b033`
and third-party provenance. The institution comparisons and examples
here are new Silmaril work. They change no upstream rules or proofs.

## Single-return terms and client imports

Take two intrinsic terms of the same effect, input context and result type.
In every relational interpretation, their denotations are equal exactly
when the compiled programs have the same finite returns on all typed inputs.
This works for open terms, arbitrary instructions and nested iteration.

Compilation preserves and reflects satisfaction, but loses syntax.
**With bare code the inverse returns a class of source equations.** Two equations
belong to the same class exactly when they have the same judgment and
the same ordered pair of compiled programs. Equality of denotations
alone does not identify equations.

| Import | Public interface |
|---|---|
| [`Silmaril.SSA.CompiledInstitution.Thms`][source] | The source institution and the exact quotient construction |
| [`Silmaril.Calculi.CompiledInstitution.Thms`][api] | Both native targets, their admissibility conditions, three natural isomorphisms and the compiler factorization |
| [`Silmaril.Calculi.CompiledInstitution.Annotated`][annotated] | Full source syntax and native typing derivations, without a quotient |
| [`Silmaril.Calculi.CompiledInstitution.Examples`][examples] | Syntax collisions, a typed non-image and separating interpretations |

All names below are relative to `Silmaril.SSA.CompiledInstitution`.
The concrete compiler imports [SSABridge][bridge] in the Calculi region.
The SSA region stays independent of Calculi.

## Single-return endpoints

For each effect `ε`, `Source ε S` is the existing
`CalculusInstitution.Equation (direct ε) S`. Its two sides are
`SSA.Tm S ε Γ A`. A [target side][target] is native code with
propositional image evidence. It carries no source term as data.

| Isomorphism in coINS | Source sentence classes | Target sentences |
|---|---|---|
| `Backend.institutions .iter ε` | Intrinsic equations modulo equality after `toIter` | Equations of exactly typed positional LetIter terms |
| `Backend.institutions .region ε` | Intrinsic equations modulo equality after `toRegion` | Equations of actual single-exit compiler outputs |
| `CPS.institutions ε` | Admitted LetIter equations modulo equality after `compileSingle` | The same compiled region equations |

`iter_iff` characterizes the LetIter image by exact native typing at
`context Γ` and `typeCode A`, with no free names. At the lower effect
it also requires syntactic purity. `region_iff` requires literal CPS
compilation of such a term. `region_typed` proves typing and scope.
At the upper effect `represent` covers every exactly typed single-exit
region **up to** the existing operational observation relation.

`Backend.raw` and `CPS.raw` are comorphisms on actual equations
before taking classes. `CPS.chain` identifies their composite with
direct region compilation. `Backend.iso` and `CPS.iso` are the
natural isomorphisms of room functors. `Image.read_compile` and
`Image.compile_read` give the two sentence round trips.
`Image.read_map` proves naturality of the inverse. Readback uses
classical choice of a representative of a unique class.
It does not decide whether an arbitrary raw region is in the image.

### Recovering the entire source

The [annotated isomorphism][annotated] offers a lossless endpoint.
`Annotated.Side` contains the positional term and one native
`Derivation` with that exact input context and result type.
It contains no intrinsic term. At the upper effect every such
derivation is admitted. At the lower effect the term must also be
syntactically pure. `HasType` alone is a proposition and does not
retain the intermediate types.

`Annotated.injective` and `onto` establish a bijection by induction
on the intrinsic term and the native derivation, respectively.
`Annotated.terms` and `equations` give the inverse functions.
`Annotated.institutions` compares the **original** source equations
with these annotated equations. `read_compile` recovers the literal
source, and `compile_read` recovers the same native derivation.
There is no extra assumption that this derivation came from the compiler.

The inverse and the action on derivations use classical choice of
the uniquely determined intrinsic term. `Annotated.read_map` proves
naturality. `forget_map` recovers the direct instruction action on
bare code, and `forget_iff` proves agreement of both native tests.
`Annotated.chain` factors each original comorphism through the
unquotiented isomorphism. Runtime evaluation and forward compilation
do not use readback. A bare region still loses let grouping.

## Signature change and models

The [signature category][signature] allows substitution of compound types
for base sorts and noninjective maps of both instruction sets. It checks
their complete profiles. Source substitution goes under every binder.
The [target action][natural] changes the judgment and relabels native
instructions. `iter_map`, `region_map` and `Backend.natural` identify
these actions with compilation after substitution. `compile_map` also
allows arbitrary CPS continuations and variable assignments.

The [source][defs] and targets share the groupoid of interpretations
over Krishnaswami’s relational indexed Elgot Freyd category on types,
at any fixed carrier universe. Pure primitives are functions. An effectful
primitive returns a set of possible results. Iteration uses finite
reachability. The model maps in the isomorphisms are identities on the
whole groupoid. Signature change uses the existing reduct of primitive
interpretations and model isomorphisms.

[Target satisfaction][comparison] calls the native evaluators using
`SSABridge.Relational.step`, tagged base values, packed environments and
unit state. It compares every label and runtime result. `exits_emit`
shows that only label zero and packed, well-typed results can occur.
`test_compile` and `satisfaction` prove the two satisfaction laws.
`test_modelIso` handles model arrows. `linked_iff` compares with
the linked Freyd institution after inlining. `entails_iff` includes
arbitrary premises. None of these tests interprets a target by choosing
a source preimage.

## What the counterexamples distinguish

- `Examples.erasure_collision` varies an unused summand in a case.
  Distinct intrinsic equations compile identically at either effect.
  `annotated_separated` distinguishes them by their typing derivations.
- `Examples.cps_collision` changes the grouping of nested lets.
  The LetIter terms differ and the compiled regions coincide.
- `Examples.immediate_typed` and `immediate_not_image` use a direct
  jump carrying unit. A compiler output passes variables on jumps.
- `Examples.constants_separated` and `constants_collapsed` show
  that identifying opcodes can change truth in a fixed interpretation.
  The satisfaction law compares with the **reduct** of that model.
  `spin_separated` distinguishes a loop with no return from a unit return.

These are different from [the native abort and entry-let countermodels][equations].
`Backend.sound` uses `SSA.Eqv` as sufficient evidence. This development
proves no converse from relational validity to derivability and equates
no competing sets of proof rules. Equality of finite result sets cannot
distinguish all divergent or faulting executions. Arbitrary stateful
handlers, concurrent programs, independently chosen target models and
programs outside the specified images are beyond these isomorphisms.

## Numbered exits from lexical trees and flat graphs

The [numbered-exit API][exits] compares a different pair of languages.
Names in this section are relative to `Silmaril.SSA.CompiledInstitution.Exits`.
The judgment is an input context and an ordered context of exit payload
types. Both may be empty. The following are instances of
`Presentation.institutions`.

| coINS isomorphism | Raw source operand | Operand in the exact λSSA image |
|---|---|---|
| `tree.institutions` | `SSA.Rgn S Γ K` | `recordRegion r.tr` |
| `graph.institutions` | `SSA.Ord.WfProg S Γ K` | `recordRegion (g.der.reg g.prog).tr` |
| `strictTree.institutions` | `SSA.Ord.SRgn S Γ K` | `recordRegion r.rgn.tr` |

The graph endpoint includes the original blocks, interface, rooted
dominator tree and typing derivation. Each graph uses its own derivation.
By [construction][exitdefs], the source semantics specializes
`Freyd.lexical` or `Freyd.program` with the same relational model
groupoid as above. Target operands contain native code and propositional
evidence only. `typed` checks the scope and ordered exit types of every
admitted region.

For a model `M`, `returns_emit` identifies each native return `(l, v)`
with a relational source result packed as `recordTag l v`, with
`l < K.length`. The newest exit is zero. `adequate` proves that equality
of these native return predicates is exactly equality of the two source
denotations. The quotient lifts the **source** evaluator. The target runs
[SSABridge’s numbered λSSA evaluator][labelmodel] independently.

The signature action here uses the library’s linked equations. It
postcomposes the link into the ambient vocabulary and evaluates the
local terms in the reduct. It preserves all local names, indices and
dominance evidence. `classify_eq` characterizes the kernel on whole
sentences, retaining the local signature, link, interface and the two
compiled spellings. `factor`, `read_compile`, `compile_read`, `natural`
and `read_map` give both directions of the natural comparison.
`satisfaction`, `modelIso` and `entails_iff` cover signature change,
model arrows and arbitrary premises. Readback uses classical choice.
This action does not substitute through an ordinary graph’s derivation.

### Exactly which images coincide?

[Graph nesting and strict tree erasure][images] preserve the emitted
syntax in both directions. `graph_image` proves equality of these two
images. `graphStrict` bundles the resulting isomorphism on classes.
`inclusion` and `nest_compile` describe the embedding into general trees.
[Indexed spellings][indexed] yield the same respective images by
expansion and quotation. `indexedTrees` and `indexedGraphs` retain the
indexed dialect’s ambient signatures.

**The graph image is a proper subset of the general tree image at every
interface.** [`graph_proper`][separation] uses the shape of the entry
inside the exit dispatcher. For a graph it starts with a binding.
Prepending one immediately returning iteration to any lexical tree
starts that entry with a nested control-flow graph. `entryLoop_eqv`
and `entryLoop_returns` show that this change preserves source provable
equality and every finite return. `graph_represents` finds one graph
with the original tree’s returns in all models via strictification.
This explains why the [provable-equation comparison][nesting] can cover
both grammars without identifying their literal compiler images.

The [two-exit check][exitexamples] uses two unit payloads.
`Examples.jump_iff` computes the exact exit and payload by native
evaluation. `tree_separated` and `graph_separated` refute the equation
swapping those exits in every interpretation. `empty_exits` rules out
all returns when no exits are declared. There is no claim of operational
completeness for arbitrary independently interpreted native code or
equivalence of the rewrite calculi.

### Direct instruction relabeling without a target link

[`Inlined.institutions tree` and `Inlined.institutions graph`][inline]
apply when a client needs code in the ambient signature. Both operands
are compiled in their common local vocabulary. `Inlined.spell` then
substitutes types into the input and exit contexts and maps each native
instruction through the link. The target stores this interface, the two
regions and propositional admission evidence. A witness must supply
**one common source signature and link** for both sides. Identity
links give the literal local outputs. The full image also allows
arbitrary profile-preserving changes of vocabulary.

[`Inlined.record_map`][relabel] commutes this transformation through
direct-style compilation, tag repacking and exit dispatch.
`mapped_typed` checks the relabeled code at the new interface.
`adequate` compares evaluation in the ambient model with source
equality in its reduct, even if two opcodes coincide or a base sort
maps to a compound type. No equality of raw runtime values across
differently typed models is presumed.

[`Inlined.chain`][inlinecomparison] factors the translation through
the linked target. `Inlined.class_eq` identifies source sentences
exactly by equality of the ambient interface and both relabeled
regions. The general `Image` equivalence supplies the two natural
inverses. This construction reuses the same model category and
preserves and reflects consequence with arbitrary premises.
The [image equalities, strict inclusion and finite-return coverage][inlineimages]
survive relabeling. The proofs do not require a dominance-preserving
action on the graph’s local typing derivation.

The [examples][inlineexamples] give different local links with the
same emitted code. Another equation jumps to the same exit with
the results of two distinct instructions. A Boolean interpretation
separates them. After mapping both instructions to one, every
interpretation satisfies the relabeled equation.

## Source correspondence and replay

The inputs from the pin are `lean/SSA/Iter/{Syntax,Sem,Eqv,Sound}.lean`
and `lean/SSA/Model/Rel.lean`. The numbered comparison uses
`lean/SSA/Lex/Syntax.lean`, `Lab/{Record,Sound}.lean`,
`Trans/{Defs,Denot}.lean` and `Ord/{Reg,Strict,Erase}.lean` under the
same `lean/SSA` root. See the [port guide][port],
[existing equational institutions][calculus] and [SSABridge relational
adequacy][rel]. The institutions use Silmaril’s [room and corridor
formalization][rooms] and [isomorphism constructors][iso].

```sh
make check CHECK_TARGETS="+Silmaril.Calculi.CompiledInstitution.Examples +Silmaril.Calculi.CompiledInstitution.Exits.Inlined.Examples"
SILMARIL_REPLAY_MODULE=Silmaril.Calculi.CompiledInstitution.Thms \
  lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
```

[notice]: ../../../NOTICES/KrishnaswamiSSA/README.md
[port]: ../ssa-krishnaswami.md
[source]: ../../../Silmaril/SSA/CompiledInstitution/Thms.lean
[defs]: ../../../Silmaril/SSA/CompiledInstitution/Defs.lean
[target]: ../../../Silmaril/Calculi/CompiledInstitution/Defs.lean
[api]: ../../../Silmaril/Calculi/CompiledInstitution/Thms.lean
[natural]: ../../../Silmaril/Calculi/CompiledInstitution/Natural.lean
[comparison]: ../../../Silmaril/Calculi/CompiledInstitution/Comparison.lean
[annotated]: ../../../Silmaril/Calculi/CompiledInstitution/Annotated.lean
[examples]: ../../../Silmaril/Calculi/CompiledInstitution/Examples.lean
[signature]: ../../../Silmaril/SSA/CalculusInstitution/Signature.lean
[bridge]: ../../../Silmaril/Calculi/SSABridge/Defs.lean
[rel]: ../../../Silmaril/Calculi/SSABridge/Relational/Thms.lean
[calculus]: ssa-equations.md
[equations]: ssa-native-equations.md
[rooms]: ../../../Silmaril/Logic/Institution/Basic.lean
[iso]: ../../../Silmaril/SSA/IndexedProducts/Institution.lean

[exitdefs]: ../../../Silmaril/Calculi/CompiledInstitution/Exits/Defs.lean
[exits]: ../../../Silmaril/Calculi/CompiledInstitution/Exits/Thms.lean
[images]: ../../../Silmaril/Calculi/CompiledInstitution/Exits/Images.lean
[indexed]: ../../../Silmaril/Calculi/CompiledInstitution/Exits/Indexed.lean
[separation]: ../../../Silmaril/Calculi/CompiledInstitution/Exits/Separation.lean
[exitexamples]: ../../../Silmaril/Calculi/CompiledInstitution/Exits/Examples.lean
[labelmodel]: ../../../Silmaril/Calculi/SSABridge/LabelModel/Thms.lean
[nesting]: ../../../Silmaril/SSA/IndexedKrishnaswami/Nesting.lean
[inline]: ../../../Silmaril/Calculi/CompiledInstitution/Exits/Inlined/Thms.lean
[relabel]: ../../../Silmaril/Calculi/CompiledInstitution/Exits/Inlined/Relabel.lean
[inlinecomparison]: ../../../Silmaril/Calculi/CompiledInstitution/Exits/Inlined/Comparison.lean
[inlineimages]: ../../../Silmaril/Calculi/CompiledInstitution/Exits/Inlined/Images.lean
[inlineexamples]: ../../../Silmaril/Calculi/CompiledInstitution/Exits/Inlined/Examples.lean
