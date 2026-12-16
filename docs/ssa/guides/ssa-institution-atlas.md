# Using SSA institutions for translation validation

**Neel Krishnaswami** wrote *ssa-v2*, including its calculi, semantics
and proofs. The [notice](../../../NOTICES/KrishnaswamiSSA/README.md)
records permission, attribution and revision
`80df7eaef18731316a51ccf036a32b6eb662b033`.
The earlier λSSA follows **Jad Ghalayini and Neel Krishnaswami**,
[*The Denotational Semantics of SSA*](https://arxiv.org/abs/2411.09347v2).
See also [Ghalayini’s thesis notice](../../../NOTICES/imbrem-thesis/README.md).
The Atlas examples and proofs are new Silmaril work. They change no source rule.

Suppose a compiler changes a program. **What must stay equal?** Choose
the row before choosing a validator. An equation about finite returns
alone can miss a new fault or a change of effects before divergence.

| What you need to preserve | Start here |
| --- | --- |
| The same program under a different tuple or variant spelling | [Expansion and nesting](#change-a-presentation) |
| A typed equation under changes of vocabulary or effect representation | [Equations and models](#choose-an-equation-and-its-models) |
| Numbered jumps, a typing derivation, or returns, faults and divergence | [Isotope and intrinsic SSA](#cross-between-the-two-ssa-families) |
| MLIR block results, branch arguments or loop behavior | [MLIR fragments](#validate-an-mlir-lowering) |
| Ownership, framed outcomes and obligations throughout execution | [Separation contracts](#carry-a-contract-to-execution) |

Import [`Silmaril.SSA.InstitutionAtlas.Thms`][atlas] for the client
theorems, or use the smaller imports in the examples. The Lean blocks
are independent files. The [check commands](#run-the-examples) build
their dependencies. Atlas names below omit `Silmaril.SSA.InstitutionAtlas`.

## Remove a redundant switch

A producer computes either an `A` or a `B`. Both arms rebuild the
original tag and jump to the same exit. Remove the case, keeping a
strict binding so the producer still runs once.

```lean
module
import Silmaril.SSA.InstitutionAtlas.Dispatch

open SSA SSA.Indexed Silmaril.SSA.InstitutionAtlas
open scoped Silmaril.SSA.LabelSyntax

variable {S : Sig} {Γ : Ctx S} (A B : S.Ty)
    (p : Expr .mixed S .imp Γ (.sum A B))

example :
    Rgn.Eqv
      (lexSSA% [] [out] {
        case! embed(p.expand) of | x => br out(inl(x)) | y => br out(inr(y))
      } : Rgn S Γ [.sum A B])
      (lexSSA% [] [out] { let z ← embed(p.expand); br out(z) }) :=
  Dispatch.eliminate (.indexed (.inr rfl)) (two A B) p
```

`case!` and `←` check the producer at the upper effect bound. A jump
argument is pure. The first bracket names a prefix of the value context,
the second names exits. `embed` inserts a term in the current scope.
The [region syntax guide](ssa-region-syntax.md) also covers `where`,
`ssaBlock%`, `strictSSA%` and `wfSSA%`.

Use the [same proof][dispatch] at three stages.

1. `Dispatch.eliminate` works at **any** admitted arity. Its conclusion
   `Rgn.Eqv` means λ_lab can derive equality after translating both trees.
2. `Dispatch.flat_agree` strictifies and flattens both sides. The graphs
   agree modulo inherited region equality, even across different spellings.
3. `Dispatch.compiled_valid` keeps two operands in the finer expansion
   quotient, links the equation into a possibly larger vocabulary and tests
   the compiled λ_lab sentence in a model with isomorphisms of effects.

## Change a presentation

[Ordered arities](ssa-indexed-products.md) are shared by
[Krishnaswami’s calculi](ssa-indexed-krishnaswami.md) and
[Isotope](indexed-lambda-ssa.md). `.binary` admits 0 and 2,
`.unaryBinary` adds 1, `.indexed` uses indexed nodes of any finite arity,
and `.mixed` admits indexed nodes alongside ordinary 0 and 2.

A tuple has fields `A : Fin n → S.Ty`. A variant has **one** tag `i`
with payload of type `A i`. For names `X`, choose `e : Fin n ≃ X`,
use `A ∘ e` for a family over `X`, and select with `e.symm`.
The choice fixes evaluation order.

| Arity | Product expansion | Coproduct expansion |
| --- | --- | --- |
| 0 | Unit | Empty, no injections |
| 1 | The field | The payload, still bound by a strict switch |
| 2 | Ordered pair | Left or right |
| 3 | `A × (B × C)` | `A + (B + C)` |

Larger arities continue to the right. No padding is inserted. A nesting
or permutation can change the expanded type. Supply a bijection
`(Σ i, Fin (width i)) ≃ Fin n` to move the **computed values**.
`finSigmaFinEquiv` gives row order. [`Layout.cancel`][layout] removes two
inverse conversions on the tuple input of a call and two on its variant
result. `Layout.dispatch_valid` sends the equation to λ_lab. The argument
and body may both perform effects. Permuting their evaluations or
duplicating the producer to project its fields requires separate laws.

**Choose the equality used by the inverse.**

- On raw signatures, `SSA.Indexed.signatureEquivalence` expands instruction
  profiles. Arrows check endpoints after expansion and preserve purity.
  On operands, `expand_quote` is literal, while `Split.quote_expand_class` returns
  the original **class modulo identical expansion**. Use
  `SSA.Indexed.expansionIso`, `quotationIso` and `changeDialect` with
  `expressions`, `controls`, `values`, `computations`, `trees` or
  `programs`. EEC† has value products and sums, computation `withs`
  and `oplus`, and corresponding label and return types.
- For [tree versus flat SSA](ssa-indexed-regions.md), a flat program
  supplies typed blocks, a rooted parent relation and a dominance
  derivation. Nest with that derivation. The reverse uses strictification
  and noncomputable erasure. `SSA.Indexed.Provable.nestingIso` takes
  **classes modulo inherited equality after nesting**.
  `Provable.graph_eq_valid_iff` detects this equality in all small
  categorical interpretations. Graph names and layout can change.
  [`nest_change`][nest] proves that nesting and changing dialect in
  either order give the same natural isomorphism.
- In category theory, chosen products and coproducts can themselves differ.
  `IndexedProducts.Categorical.productIso` and `coproductIso` preserve
  each projection or injection naturally. Their comparisons compose.
  They give value isomorphisms, with no permission to reorder effects.

## Choose an equation and its models

In [`Silmaril.SSA.CalculusInstitution`](ssa-equations.md), a judgment
fixes the types, context and any stoup (distinguished computation
variable). `Equation` has two terms at that judgment. `e.native` uses
the identity vocabulary map. A linked `Sentence` is `⟨X, f, e⟩` where
`f : X ⟶ S`. Mapping a sentence postcomposes `f`. Inlining actually
substitutes sorts and opcodes. Two distinct local primitives can become
one. Reflecting a proof back through such a link can fail.

A [room](../../../Silmaril/Logic/Institution/Room.lean) has sentences,
a category of models and a satisfaction test `Sat`. A corridor `c`
translates sentences forward and models backward. `c.sat` states
`target.Sat M (c.sen x) ↔ source.Sat (c.mod.obj M) x`.
`c.entails_map` transports a consequence with all its premises.
`c.entails_map_iff` can reflect it if every source model has an expansion.
Neither fact alone gives inverse translations.

An institution varies these rooms over signatures. For an isomorphism
`i` of room functors, `i.hom.app S` and `i.inv.app S` give inverse
corridors. Naturality includes the action on model morphisms. When
signature categories differ, `IndexedProducts.forward_reverse` and
`reverse_forward` identify the composites along the signature unit
and inverse counit. Use `IndexedProducts.coInsIso` to bundle an
isomorphism over common signatures.

| Intrinsic judgment in `SSA` | Evaluator | What the test sees |
| --- | --- | --- |
| `Tm S ε Γ A` | `Freyd.iter ε` | Computations, including parameterized iteration |
| `Tm S .pure Γ A` | `Freyd.pure` | Value arrows before the pure embedding, which may lose distinctions |
| `LTm S Γ L P` | `Freyd.lab` | A region or a label with an extra argument |
| `Rgn`, `Ord.ARgn`, `Ord.SRgn`, `Ord.WfProg` | `Freyd.lexical`, `anfRegion`, `strictRegion`, `program` | Translation to label control after any required nesting |
| `EEC.Val`, `EEC.Cmp` | `Enriched.allVal`, `allCmp` | Full value or computation denotation, including a possible stoup |

`Freyd.iter_linked_iff`, `lab_linked_iff`, `lexical_linked_iff` and
`ordinary_linked_iff` characterize **premise-free** validity over all
small categorical models by derivability after lowering and inlining.
The direct theorem is for `.imp`. For EEC† soundness use `Side.pure`
for uniformity. These results do not give a decision procedure.

### Iteration, labels and enriched computations

Here is what an effectful call becomes when first given a continuation
and then embedded in EEC†. The result is literal syntax equality.

```lean
module
import Silmaril.SSA.LabelSyntax.Translation.Thms

open SSA Silmaril.SSA.LabelSyntax.Translation
open scoped Silmaril.SSA.LabelSyntax

example {S : Sig} (f : S.EOp) :
    ((iter% [a] { eop(f, a) } : Tm S .imp [S.esrc f] (S.etrg f)).C
      (lab% [x] [k] { call(k, x) } : Reg S _ (.arr (S.etrg f)))).toCmp =
      eec% [a] [k] { opl(f, a, fun x => call(k, x)) } := by
  rw [cps_instruction, embed_label_instruction]
```

`Freyd.C` uses dispatch to a single exit. `Freyd.D` erases the exit
shape to data and extends the context for a label. Both preserve and
reflect consequence in a common family. An arbitrary continuation
can discard information. See the [notation guide](ssa-label-syntax.md)
and [higher-order EEC†](ssa-higher-eec.md) for stored procedures.

For **inverse sentence maps** import
[`Silmaril.SSA.FreydInstitution.Thms`](ssa-freyd-institution.md).
Quotient each operand by derivable equality. Use
`FreydInstitution.Models.dispatchEquivalence` for impure λ_iter and a
single exit of shape `.arr A`. For all shapes use `Models.equivalence`
or `linkedEquivalence` and index the direct judgment by the original
exit tree and region/label index. The inverse restores dispatch and
tabulates the label argument. It acts by identity on the entire model
category. Forgetting the indices leaves a retraction. For instance,
two unit exits and one exit carrying a sum of units erase to the
same type (`D_not_injective`).

### Which models?

- `.categorical` ranges over indexed Elgot Freyd backgrounds in the chosen
  universes. `.inFamily K` selects backgrounds. `.monadic` selects strong
  Elgot monads. These choices use discrete categories of interpretations.
  For a fixed value category, `.withIsos K`, `.categoricalIsos V` and
  `.monadicIsos V` retain isomorphisms preserving iteration. The Kleisli
  inclusion is fully faithful there. This gives no general essential
  surjectivity onto Freyd backgrounds.
- [StrongIndexed](../../../Silmaril/SSA/StrongIndexed/README.md) recovers
  two strong Elgot monads from each EEC† model. [`Models.direct_consequence`
  and `label_consequence`][models] use this to transport monadic
  consequence, with premises, to the corresponding EEC† embeddings.
  For the converse model construction, `Closed.elgotModel` uses
  exponentials and equalizers in the base and coequalizers in the algebra category.
  `exists_elgotModel_iff` gives the general criterion using actions
  and free algebras.
- In the Set Kleisli model, [`Effects.same_test`][effects] compares
  the direct and continuation translations of a linked equation when
  the effects use a **common primitive interpretation**.
  `reject_direct` and `reject_via_labels` use
  the powerset monad to refute replacing an infinite loop by its seed.
- For equations between arrows of a diagram, use
  `CalculusInstitution.Diagram`. Its models are functors and its model
  morphisms are natural transformations. `Diagram.monadic` needs no
  Elgot operator and by itself gives no loop semantics.

### Can one monad give two different answers?

Yes. [`Independent.split`][independent] keeps a Set monad, its
iteration, the base objects and the pure instructions fixed. It gives the
label side new implementations of the effectful instructions.
`direct_view` and `label_view` compute the two whole reducts.

In `Independent.model d l` both sides use powersets. The equation
`identify` compares two effectful calls with Boolean results. A side
set to `false` returns false for either call. A side set to `true`
returns the opcode. Consequently `direct_test` accepts exactly when
`d = false`, and `label_test` accepts exactly when `l = false`.
All four combinations occur. In this family `agree_iff` detects
`d = l` with that single equation.

## Cross between the two SSA families

In the port, `SSA.Tm S ε Γ A` includes the typing indices in the term.
[Isotope](../../projects/logic/lambda-iter-family.md) also offers raw expressions and
regions, scope and typing predicates, proof-relevant typing derivations
and intrinsic typed interfaces. A native typed endpoint may store
**which derivation** was used. Erasure can forget annotations or
subsumption. A proof of typability alone cannot invert that loss.

| Task | Public API and boundary |
| --- | --- |
| Change spelling on native (extrinsically typed) programs | [`Silmaril.SSA.IndexedLambdaSSA`](indexed-lambda-ssa.md). `Institution.regionIso` and `iterIso` use coherent categorical models with central unit. The ordered variants carry inequalities. `Signatures.regionCompare` and `iterCompare` allow opcode maps on expanded endpoints over fixed base sorts. |
| Keep the exact typing witness | `Institution.Exact.algebraIso` and `relationalIso` retain named free contexts, native LetIter derivations and model arrows. For closing and reopening named terms check the [slot visibility conditions](ssa-categorical-reflection.md). |
| Compare executions | `Observations.regionsIso` and `termsIso` change spelling modulo expansion. `singleExitIso` compares λSSA with LetIter modulo equal returns, faults and divergence in all native operational models, over discrete scopes. Categorical multi-exit `Institution.encode` is a comorphism with a diagonal-centrality hypothesis. |
| Compile intrinsic terms | [`Silmaril.Calculi.SSABridge`](ssa-krishnaswami-bridge.md). `toIter` gives positional code and `derivation` exact typing. `toRegion` compiles with exit zero. `exits_representable` uses encoding and decoding to recover multiple exits observationally. |
| Work with flat blocks | Native `FiniteCFG` and named mutable RTL have [distinct interfaces](../../projects/logic/lambda-iter-family.md). [`PhiView`](ssa-phi-view.md) recovers columns from certified block arguments, per edge occurrence. Its variable tuples have a unit tail. The [ordinary SSA nesting API](ssa-nesting.md) instead uses a dominance derivation. |

### Recover an intrinsic term without loss

Keep the native typing **derivation** in addition to the positional
LetIter code. [`Annotated.institutions`](ssa-compiled-institution.md#recovering-the-entire-source)
then gives exact round trips on intrinsic equations. Every native
derivation at the translated judgment is admitted, with syntactic
purity required at the lower effect. Readback uses classical choice
of a unique term. For indexed expressions this means that annotated
code distinguishes precisely the binary expansion classes.

```lean
module
import Silmaril.SSA.IndexedKrishnaswami.Retract
import Silmaril.Calculi.CompiledInstitution.Annotated

open SSA SSA.Indexed Silmaril.SSA.CompiledInstitution

example {S : Sig} {Γ : Ctx S} {A : S.Ty} {d : Dialect} {ε : Eff}
    (x y : Expr d S ε Γ A) :
    Annotated.emit (j := (Γ, A)) x.expand = Annotated.emit y.expand ↔
      (Expr.split d).classOf x = (Expr.split d).classOf y :=
  Annotated.injective.eq_iff.trans ((Expr.split d).classOf_eq_iff x y).symm
```

### Validate the compiled code

The [bare-code comparisons](ssa-compiled-institution.md) use relational
interpretations and their isomorphisms. `Backend.institutions .iter ε`
covers positional LetIter at the translated type, with syntactic purity
required at the lower bound. `Backend.institutions .region ε` and
`CPS.institutions ε` cover the single-exit compiler image. The inverse
identifies source equations with **the same judgment and identical
ordered pairs of compiled terms**. Two different groupings of lets
can have identical CPS code. Even an exactly typed immediate jump with
unit can fall outside the image.

Here is a certificate for two graphs over the same inputs and exits,
even if one compiler links before translating λ_lab and the other
links after. [`link_graph`][nest] proves the λ_iter equation.
Choose `.iter` or `.region` for `b` to test the two native programs.
The whole exit variant is a single result in this test.

```lean
module
import Silmaril.SSA.InstitutionAtlas.Nesting
import Silmaril.Calculi.CompiledInstitution.Thms

open SSA SSA.Indexed Silmaril.SSA.CalculusInstitution
open Silmaril.SSA.CompiledInstitution Silmaril.SSA.FreydInstitution

example {S T : Sig} {Γ J : Ctx S} (f : SigMap S T)
    (g : Flat .mixed S Γ J) (h : Flat .binary S Γ J)
    (ok : Provable.graph g = Provable.graph h)
    (b : Backend) (M : Silmaril.SSA.CompiledInstitution.Model T) :
    let eqn : Source .imp T :=
      ⟨(f.ctx Γ, (f.lty (lty J)).erase),
        (f.ltm g.region.expand.tr).D, mapCode f (lty J) .reg h.region.expand.tr.D⟩
    b.test M (b.compile eqn) :=
  b.sound M _ (Silmaril.SSA.InstitutionAtlas.link_graph f g h ok)
```

### Preserve the exit number

A label record `SSA.lty K` erases to a padded sum where exit zero is
on the right. The native encoding puts exit zero on the left. Use
`repack` and `recordRegion` to preserve numbered jumps. Neither
encoding coincides in general with the unpadded variant of the arity
table. Here is the switch proof again, this time in the actual Isotope
evaluator at any typed input.

```lean
module
import Silmaril.SSA.InstitutionAtlas.Dispatch
import Silmaril.Calculi.SSABridge.LabelModel.Thms

open SSA SSA.Indexed Silmaril.SSA.InstitutionAtlas
open Silmaril.Calculi.SSABridge Silmaril.Isotope
open Silmaril.Isotope.Morphism.SSAIter

variable {S : SSA.Sig} {Γ : SSA.Ctx S} {d : Dialect} {n : Nat}
    (f : Form d n) (A : Fin n → S.Ty) (p : Expr d S .imp Γ (sum.fold A))

example (I : Interp S TypeModel.rel) (x : I.ctx Γ) (l : Nat) (v : Value (Relational.Atom I)) :
    let env := envOfBound (Relational.environment I Γ x)
    LambdaSSA.Semantics.Region.Eval (Relational.step I) env
        (recordRegion (Dispatch.before f A p).expand.tr) () l v () ↔
      LambdaSSA.Semantics.Region.Eval (Relational.step I) env
        (recordRegion (Dispatch.after A p).tr) () l v () :=
  Relational.leqv_record_iff I (Dispatch.eliminate f A p) x l v
```

For a certificate about two graphs, keep the exit list and the native
jump relation in the [numbered-exit institution](ssa-compiled-institution.md#numbered-exits-from-lexical-trees-and-flat-graphs).
Each operand uses its own dominance derivation. A vocabulary link
changes the model by reduct, leaving the local graph and its evidence
intact. The following proof works even with zero exits.

```lean
module
import Silmaril.SSA.InstitutionAtlas.Nesting
import Silmaril.Calculi.CompiledInstitution.Exits.Indexed

open CategoryTheory SSA SSA.Indexed
open Silmaril.SSA.CompiledInstitution

example {S T : Sig} {Γ J : Ctx S} {d : Dialect}
    (g h : Flat d S Γ J) (ok : Provable.graph g = Provable.graph h)
    (f : S ⟶ T) (M : Silmaril.SSA.CompiledInstitution.Model T) :
    let P := Exits.indexedGraph d
    (P.target.room T).Sat M
      ⟨S, f, ⟨(Γ, J), P.side (j := (Γ, J)) g, P.side (j := (Γ, J)) h⟩⟩ :=
  ((Exits.indexedGraph d).adequate (j := (Γ, J)) (M.restrict f) g h).mpr
    ((M.restrict f).interp.sound_lab ((Provable.graph_eq_iff g h).mp ok))
```

`Exits.indexedGraphs` and `indexedTrees` compare the respective
compiler images to source classes modulo identical emitted code.
The graph image equals the strict tree image (`graphStrict`). It is
a **proper subset** of the general tree image at every interface
(`graph_proper`). This is why `Provable.nestingIso` needs inherited
equations to relate graphs to **all** trees. A proof that two graphs
give the same returns need not identify their emitted code.

These two clients observe finite returns with unit state. To compare an
instruction occurring **before** divergence, see the
[resumption model](ssa-resumption-model.md) and
[native equation comparisons](ssa-native-equations.md).
`SSA.NativeEquations.Words.lexical_reflection` recovers a
[paper-fragment](ssa-lex-equations.md) proof for sequences of unit calls
followed by a unit return or silent loop. Outside that comparison,
`Abort.separation` and `Entry.separation` distinguish legacy rules from
inherited equality. Choose the abort-sequencing extension of LetIter
or the appropriate λSSA theory explicitly. These results give no
unrestricted converse for the paper rules.

### Parallel and constrained effects

In the [six Isotope tiers](../../../Silmaril/SSA/Isotope/Institution/Adapters/Thms.lean),
LetSeq, LetCase and LetIter successively admit branching and iteration.
LetPar, LetParCase and LetParIter also admit parallel pairing.
The [LetParIter institution](../../projects/logic/letpariter-institution.md) stores
typing witnesses and uses a chosen pairing in addition to iteration.
`SSABridge.toParIter` embeds sequential code. Two independent primitive
calls in a tuple do not thereby become parallel. For independent branches with
ordered results use [`Silmaril.SSA.IndexedParallel.letPar`](ssa-indexed-parallel.md).
It introduces one slot per field into the continuation. At zero it
runs just the continuation, at one it binds once, and at two it uses
the binary fork. `gather_serial` needs purity of every branch.

`IndexedParallel.toNative` identifies institutions using **identical
typed expansions**, retaining intermediate typing indices and all model
morphisms. `Profiles.between` also changes the spelling of input
and output types, including products and coproducts. For computation
syntax, `Term.par` and `bindPar` take indexed families. Sequential
data can always use the native binary pair, injections and case.
The model supplies a lawful monad, Elgot iteration and symmetric
parallel pairing.

[`Forks.replace`][forks] needs **no purity assumption**.
Keep the branches fixed and check the two continuations on every
environment extended by the result slots. The monadic bind then
preserves equality. `Forks.indexed` accepts indexed operands.
`Forks.link` proves the optimization under premises after relabelling every opcode. This argument has no
general converse. A blocked fork can leave the continuation untested.

For actual forks, joins and residual threads use the
[parallel and spawn translations](ssa-krishnaswami-bridge.md#spawning-and-residual-threads).

## Validate an MLIR lowering

Choose by the source representation. The three inverses below have
different domains. None accepts arbitrary textual MLIR.

| Fragment | Reversible comparison | Validation outside the comparison |
| --- | --- | --- |
| [Pure regionless blocks](ssa-indexed-mlir.md) with ordered, heterogeneous inputs and results | `SSA.Indexed.MLIR.mlirIso` and `lambdaSSAIso` use compiler images, indexed operands modulo expansion and independent packed models. | `validate` accepts per-operand exit certificates in a model. `validate_expansion` handles core equations under operation interpretations that can introduce isolated regions. |
| [Basic CF](mlir-ssa-cf-indexed.md) with total word operations, `br`, `cond_br`, block arguments and returns | `Silmaril.MLIRSSA.CF.Presentation.iso` compares graphs and compiled tree, flat and λSSA images modulo equal finite returns in every word model. `WordSignature.equivalence` fixes word sorts. `Packed.modelsIso` relates evaluators to packed operations. | Check return values with `Validation.check`, or compare block transfers with `Transfer.check`. |
| [Structured while](indexed-lambda-ssa.md#mlir-region-view-and-translation-validation) | `IndexedLambdaSSA.SCF.iterIso` and `ssaIso` compare observational classes. The inverse needs arbitrary LetIter code in the loop initializer and a single exit. | `validateIter` tests identical expansion, `validateRegion` tests the encoding. Both require decidable opcode equality and cover all native observations on success. |

The pure compiler can go through **any** indexed spelling and produce
the same institution isomorphism to λSSA as the direct route.

```lean
module
import Silmaril.Calculi.IndexedKrishnaswami.Thms

open CategoryTheory SSA.Indexed Silmaril.MLIRSSA

example (d : Dialect) :
    MLIR.mlirIso d ≪≫ MLIR.lambdaSSAIso d =
      Backend.lambdaSSA.iso := by
  unfold MLIR.mlirIso MLIR.lambdaSSAIso
  rw [Iso.trans_assoc, Iso.symm_self_id_assoc]
  exact Iso.self_symm_id_assoc _ _
```

Basic CF binds one result per instruction, with tuple-valued transfers
and returns. In a fixed evaluator, validate a flat lowering against a
different candidate compiled to native λSSA.

```lean
module
import Silmaril.Calculi.MLIRSSA.CF.Validation

open Silmaril.MLIRSSA.CF

example {O : Silmaril.MLIR.Pure.OpSignature} {a : Interface}
    (g h : Program O a) (M : Model O) (n m : Nat)
    (ok : Validation.check g.2 M.eval h.2 M.eval n m = true) :
    let p := Presentation.forms .mixed .flat
    let q := Presentation.forms .binary .lambdaSSA
    p.observe M (p.compile g) = q.observe M (q.compile h) :=
  Validation.checked g M _ _ h ok
```

The return checker needs both graphs to finish within the respective
budgets on **every** input. A timeout is inconclusive. For cycles or an
ordered multi-result body, use the [transfer examples][transfer] with
matching label tables. They check each block on all inputs, including
unreachable ones. The switch/assert checker distinguishes an abort
from a transfer but abstracts from diagnostic text. Exhaustive word
enumeration grows exponentially with total input width.

For structured loops, [`Loops.different_spelling`, `same_class` and
`all_observations`][loops] show that adding a unary wrapper changes
the syntax while passing validation. `Loops.via_iter` proves equality
of the two natural isomorphisms to single-exit λSSA. The region view
and a concrete dialect with restricted operation bodies have different
expressive power.

## Carry a contract to execution

Choose a [separation institution](ssa-institution-adapters.md) when the
judgment mentions resources, locks, obligations or changing frames.
A Freyd equation alone does not establish a concurrent safety contract.

1. Prove a lexical contract for the nesting of a well-formed indexed
   graph `g` in `SSA.Std.sig`. [`Contracts.graph_iff_tree`][contracts]
   identifies this contract with the ordinary one on `g.expand.prog`
   using **its own** entry derivation. The proof uses literal expansion.
2. Apply `Contracts.run_graph` to an input `γ`. The release/acquire
   scheduler reserves the support of `γ`. Total mode also requires
   `Discharged L γ` at the exits. The name type is infinite with
   decidable equality. The conclusion keeps the graph as the program
   name and includes the framed exit postcondition.
3. For whole-cell SC, TSO or release/acquire words, use the separate
   `SeparationInstitution.Dialects` API. Dropping the conflict-free
   guard needs a race-freedom argument. Scheduler progress and fairness
   require their own [hypotheses](ssa-fair-pools.md).

For [indexed refinement and concurrency](ssa-indexed-concurrent.md),
fix the machine, resources, context and input and exit sorts.
`SSA.Indexed.RControl.institutionIso` and `CControl.institutionIso`
invert expansion on classes of code by changing names in the linked
signatures. `CControl.equationIso` treats pairs of operands.
`RJudgment.holds_iff` and `CJudgment.sem_iff` recover the native
judgments. The comparison leaves model-dependent assertions, effect
interpretations and obligation tokens fixed. It does not turn a refined
machine into a concurrent one.

[`Contracts.run_label`][contracts] takes a safety contract for an
indexed concurrent label all the way to release/acquire execution.
The name in the contract is the raw indexed term. Its reserve is
`supp γ ∪ supp x` for environment `γ` and label argument `x`.
Total mode still requires discharge at the exits.

For refined actions use [implementation maps](ssa-implementation-maps.md).
In concurrent judgments `Valid` tests safety of both sides, whereas
`Sem` also tests the chosen equality. Check the
[stoup substitution restriction](ssa-refined-concurrent.md) when using
the read-only invariant rule. See the [explicit corrections](../ssa-v2/corrections.md)
for the changes to particular source claims.

## Run the examples

With the repository’s pinned toolchain, save any one Lean block as
`Client.lean` and run from the repository root.

```sh
lake build --wfail +Silmaril.SSA.InstitutionAtlas.Thms +Silmaril.SSA.LabelSyntax.Translation.Thms \
  +Silmaril.Calculi.SSABridge.LabelModel.Thms +Silmaril.Calculi.IndexedKrishnaswami.Thms \
  +Silmaril.Calculi.MLIRSSA.CF.Validation +Silmaril.Calculi.CompiledInstitution.Annotated \
  +Silmaril.Calculi.CompiledInstitution.Exits.Indexed
lake env lean -DwarningAsError=true Client.lean
lake env leanchecker --fresh Silmaril.SSA.InstitutionAtlas.Thms
```

The downstream examples import `Calculi` directly so the Atlas stays
within the [SSA region’s dependencies](../../../regions.toml).
To inspect a proof, use `#print axioms Silmaril.SSA.InstitutionAtlas.nest_change`
after importing the Atlas.

## Source correspondence

Krishnaswami’s `notes/ssa.md` §§1–4 covers trees, blocks and labels.
His `notes/lambda-iter-and-eec.md` §§1–5 and `notes/proofs.md` §§5–9
cover iteration, translation and models. See `notes/concurrent/model.md`
and `notes/concurrent/theorems.md` for concurrent judgments. The
[port guide](ssa-krishnaswami.md) maps the Lean sections to public
headers and preserves the scholarly references, including
[Egger, Møgelberg and Simpson](https://arxiv.org/abs/1209.4268)
on EEC. For the satisfaction condition see
[Goguen and Burstall](https://doi.org/10.1145/147508.147524).

[atlas]: ../../../Silmaril/SSA/InstitutionAtlas/Thms.lean
[dispatch]: ../../../Silmaril/SSA/InstitutionAtlas/Dispatch.lean
[layout]: ../../../Silmaril/SSA/InstitutionAtlas/Layout.lean
[nest]: ../../../Silmaril/SSA/InstitutionAtlas/Nesting.lean
[models]: ../../../Silmaril/SSA/InstitutionAtlas/Models.lean
[forks]: ../../../Silmaril/SSA/InstitutionAtlas/Forks.lean
[independent]: ../../../Silmaril/SSA/InstitutionAtlas/Independent.lean
[effects]: ../../../Silmaril/SSA/InstitutionAtlas/Effects.lean
[loops]: ../../../Silmaril/SSA/InstitutionAtlas/SCF.lean
[contracts]: ../../../Silmaril/SSA/InstitutionAtlas/Contracts.lean
[transfer]: ../../../Silmaril/Calculi/MLIRSSA/CF/Transfer/Checks.lean
