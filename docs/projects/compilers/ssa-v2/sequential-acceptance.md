# Sequential SSA acceptance supplement

[Neel Krishnaswami](../../../../NOTICES/KrishnaswamiSSA/README.md) wrote
*ssa-v2*. For λSSA see [Jad Ghalayini and Neel Krishnaswami,
*The Denotational Semantics of SSA*](papers.md).
The reference is `80df7eaef18731316a51ccf036a32b6eb662b033`
(15 December 2026). The three source notes used here,
`notes/proofs.md`, `notes/lambda-iter-and-eec.md` and `notes/ssa.md`,
are unchanged at `418a92e` and `b387723` (16 December).
The two term-model comparisons below are new Silmaril proofs.

**Decision.** The sampled sequential translations and institution laws
hold for the judgments in the [matrix](#finite-coverage-matrix).
One remark in `proofs.md` §9.5 needs qualification. The term model
**need not** be Kleisli. It *can* be Kleisli without a distinguished
computation type constructor. Both examples keep the syntactic base.
Krishnaswami’s [completeness theorem](../../../../Silmaril/SSA/Krishnaswami/Complete/Freyd/Thms.lean)
for the two calculi over small Elgot Freyd models is unaffected.

## Which model and which image?

Fix a signature `S`. Its pure category `Syn S` has types as objects
and classes of pure terms in one variable as arrows. The computation
arrows of `Syn.K S` are classes of impure-grade terms modulo `Eqv`.
[`model S`](../../../../Silmaril/SSA/TermModelImage/Defs.lean) pairs this background with
`Syn.interp S`, the actual interpretation of the symbols.

In the namespace `SSA.TermModelImage`, `InImage S` means that a
strong Elgot monad model at **this signature and base** maps to a
model isomorphic to `model S` under the
[Kleisli inclusion](../../../../Silmaril/SSA/CalculusInstitution/KleisliImageModels.lean).
The isomorphism respects the primitive assignments. The
[theorems](../../../../Silmaril/SSA/TermModelImage/Thms.lean) give two equivalent tests.

* `inImage_iff_representable` asks for a pure type `X` for each result
  `A` and a bijection `(Δ ⟶ X) ≃ (Syn.K S).Hom Δ A` natural in
  pure substitutions of `Δ`. Any existing type can serve as `X`.
* `inImage_iff_realization` asks for a strong Elgot monad on `Syn S`
  and an indexed Freyd equivalence intertwining iteration for every
  loop body with a parameter. The [representation theorem](../ssa-kleisli-image.md)
  constructs the monad and transports the interpretation.

| Fixed signature | Decision and reason |
|---|---|
| [`SequentialFoundations.inconsistent`](../../../../Silmaril/SSA/SequentialFoundations/Separation/Defs.lean) has no base sorts, one pure `1 → 0` symbol and no effectful symbols. | **Inside.** `inconsistent_inImage` uses `inImage_of_unit_to_zero`. A pure zero term with unit input suffices. The [unit-to-zero theorem](../../../../Silmaril/SSA/CalculusInstitution/KleisliImageSurjectivity.lean) uses collapse of parallel arrows and representation by the terminal object. This signature [equates the two injections](../../../../Silmaril/SSA/SequentialFoundations/Separation/Thms.lean). |
| `tickSig` has no base sorts or pure symbols and one effectful `1 → 1` symbol. | **Outside.** `tick_distinct_tags` separates the injections. `ticks_injective` distinguishes all request counts by [ordered word equality](../../../../Silmaril/SSA/NativeEquations/Words/Thms.lean). `finite_unit_hom` uses [closed normal forms](../../../../Silmaril/SSA/LexEquations/Normal/Thms.lean) and requires only an empty pure alphabet. `tick_no_encoding` rules out even an injection into pure arrows from unit to any one type. Hence `tick_unrepresented` at unit and `tick_not_inImage`. |

This settles the unrestricted negative reading of the remark
(`proofs.md` lines 2807–2811). The positive example is degenerate.
There is no classification here of which consistent signatures have
representations. Being outside the image does not by itself imply a
difference in equation theories. The source expressly leaves
completeness for the smaller monadic class open.

## Use the results

```lean
module
import Silmaril.SSA.TermModelImage.Thms

open SSA SSA.TermModelImage
open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

example : (embed (Syn SequentialFoundations.inconsistent)
    SequentialFoundations.inconsistent).essImage (model SequentialFoundations.inconsistent) :=
  inconsistent_inImage

example : ¬ Representable (Syn.K tickSig).toIndexedFreyd :=
  fun h => tick_not_inImage ((inImage_iff_representable tickSig).mpr h)

#print axioms inconsistent_inImage
#print axioms tick_not_inImage
```

The [single-import clients](../../../../Silmaril/SSA/TermModelImage/Checks.lean) also extract
an actual model isomorphism and rule out a unit hom-set bijection for
an ordinary monad, without using its iteration laws.

```sh
make check CHECK_TARGETS=+Silmaril.SSA.TermModelImage.Checks
lake env leanchecker --fresh Silmaril.SSA.TermModelImage.Checks
```

## Finite coverage matrix

The [release checklist](release.md#release-checklist) ranges more widely.
These rows give the tests used for sequential claims only. Each comparison
specifies what the two directions recover.

| Calculi and translations | Scope of the result | Worked test |
|---|---|---|
| [λ_iter ↔ λ_lab](../../../../Silmaril/SSA/Krishnaswami/Trans/Equivalence/Thms.lean), `proofs.md` §§4–6, 9 | `Eqv.iff_C` uses a returning continuation. `LEqv.iff_D` extends the input for a label. [`Cren_size`](../../../../Silmaril/SSA/CalculiTranslations/Size.lean) bounds syntax growth with sharing. | [Substitution through loop and fix](../../../../Silmaril/SSA/LabelSyntax/Thms.lean), [n calls returning x + n](clients.md#generate-a-typed-program) |
| [EEC† and effects](../../../../Silmaril/SSA/CalculiTranslations/Bridge.lean), §§7–8 | CPS compares two EEC† equations under pure uniformity. Involution is equational. [Graded bounds](../../../../Silmaril/SSA/GradedIteration/Exact.lean) allow equal representatives and require models respecting primitive costs. | [Dual loses an impure application](current.md#eec-duality-and-purity), [feedback changes the structural grade](../../../../Silmaril/SSA/GradedIteration/Sharpness.lean) |
| [Paper equations](../ssa-lexical-reflection.md), `ssa.md` §§2–5 | `paper_iff` and `region_iff_inherited` reflect at loop-free expression endpoints, including recursive blocks. [Strict conversion](../../../../Silmaril/SSA/SSAOrdinary/Paper/Thms.lean) and [tree/flat round trips](../../../../Silmaril/SSA/IndexedKrishnaswami/Nesting.lean) recover inherited equality on dominance-certified graphs. | [Calls with no reply](../../../../Silmaril/SSA/ExpressionReflection/Examples.lean), [cyclic readback](../../../../Silmaril/SSA/LexicalReflection/Examples.lean), [duplicate loops and hidden jumps](../../../../Silmaril/SSA/LexicalComparison/Examples.lean) |
| [LetSeq, LetCase and LetIter](../../../../Silmaril/Calculi/SSABridge/Fragments/Thms.lean) | Typed lower tiers embed into positional LetIter. [Full reflection](../../../../Silmaril/Calculi/SSABridge/Reflection/README.md) uses matching symbols, empty free names and arbitrary bound contexts. Historical equality requires abort sequencing on both sides for the general theorem. | [Different loop states and D inequations](../../../../Silmaril/Calculi/SSABridge/Reflection/Checks.lean), [historical abort separation](../../../../Silmaril/SSA/NativeEquations/Abort.lean) |
| [LetPar, LetParCase and LetParIter](../ssa-indexed-parallel-lower.md) | The sequential image is independent of the pairing. Equating a parallel pair with a sequential pair uses pure operands. Reordering arbitrary operands needs pairing laws. | [Sharing, cases and an effectful fork outside the image](../../../../Silmaril/Calculi/SSABridge/Dataflow/Checks.lean) |
| [Native λSSA](../../../../Silmaril/Calculi/SSABridge/Regions/Thms.lean) | Packed exits give observational representation. Return, fault and divergence comparisons use environment agreement. [Exact completeness](../../../../Silmaril/SSA/Isotope/LambdaSSA/Complete/Thms.lean) uses a strengthened region theory. | [Pure call separates native and inherited equations](../../../../Silmaril/SSA/NativeEquations/Checks.lean), [nested capture](../../../../Silmaril/SSA/IndexedLambdaSSA/Nested/Checks.lean), [blocked request, fault and packed infinite path](../../../../Silmaril/SSA/IndexedLambdaSSA/Flat/Faults/Checks.lean) |

| Institutions and models | Scope of the result | Worked test |
|---|---|---|
| [Binary, indexed and mixed](../../../../Silmaril/SSA/IndexedKrishnaswami/Institution.lean) | Operands are classes modulo identical expansion. [Both composites](../../../../Silmaril/SSA/IndexedProducts/Signatures.lean) act along the signature unit and inverse counit on sentences and model morphisms. | [Signature map identifies two effects](../../../../Silmaril/SSA/IndexedKrishnaswami/Strict/Checks.lean), [written triple fails surface typing](../../../../Silmaril/SSA/IndexedLambdaSSA/Tiers/Surface/Checks.lean) |
| [Linked equations](../../../../Silmaril/SSA/CalculusInstitution/Provability.lean) | Premise-free validity tests derivability after inlining. [C and D consequence](../../../../Silmaril/SSA/CalculusInstitution/Translations.lean) uses a common model family. Inverse maps on derivable classes retain exit shape. [Native single-exit equivalence](../../../../Silmaril/SSA/IndexedLambdaSSA/Institution/Observations.lean) uses an observational quotient. | [Erasure loses shape](../../../../Silmaril/SSA/FreydInstitution/Shape.lean), [typed nested returns](../../../../Silmaril/SSA/IndexedLambdaSSA/Tiers/Regions/Relational/Checks.lean) |
| [Ordinary and indexed Freyd categories](../../../../Silmaril/SSA/Krishnaswami/Cat/FreydEquiv/Thms.lean), `proofs.md` §§1, 8 | The native action converse needs central tensor comparisons and preservation of finite coproducts. [Two-sided EEC† realization](../../../../Silmaril/SSA/StrongIndexed/Isomorphism/Characterization.lean) has a free-algebra criterion. The closed-base construction uses equalizers and algebra coequalizers. | [Native action](../ssa-freyd-action.md), [full powerset coproducts and a base with insufficient global points](../../../../Silmaril/SSA/StrongIndexed/Tests.lean) |
| [EEC† soundness](../../../../Silmaril/SSA/Krishnaswami/EEC/Sound/Thms.lean) | Both uniformity conditions must be validated. Direct and label interpretations of an instruction may differ. [Higher-order expansion](../../../../Silmaril/SSA/HigherEEC/ExpansionThms.lean) compares validity over a closed base. | [Purity and a thunk obstruction](../../../../Silmaril/SSA/ModelPurity/Checks.lean), [first-order metalanguage](../../../../Silmaril/SSA/ModelPurity/Metalanguage/Checks.lean) |
| [Relational, categorical and monadic tests](../ssa-institution-atlas.md) | Relations and powerset agree on finite exits. A model can be outside the Kleisli image yet have the same theory as one inside. Premise-free validity across the two classes can differ over Set. | [Spin versus return](../../../../Silmaril/SSA/CalculusInstitution/Examples.lean), [three-field result and reconstruction](../../../../Silmaril/SSA/CalculusInstitution/KleisliImageExamples.lean), [pointwise agreement but costs 99 and 9](../../../../Silmaril/SSA/UnconditionalConsequence/Checks.lean) |

**Limits.** The [translation denotations](../../../../Silmaril/SSA/Krishnaswami/Trans/Denot/Thms.lean)
take a full indexed Elgot structure. The proofs use reindexing of iteration,
obtained from ordinary uniformity. A theorem on a weaker structure would
have a different hypothesis. The above tests leave full EEC† completeness,
linear data, the paper’s exact uniformity class and monadic completeness
over arbitrary bases separate. They give no universal reflection theorem
for historical native graphs or effectful forks.

## Reproduce the matrix

At [`d8f664f9`](https://github.com/hiloopai/silmaril-lean/commit/d8f664f9c0474645416b137479ac83f52fdd1fc3)
the following 47 roots elaborated with warnings fatal. The two new
§9.5 witnesses above are additional to that sample.

<details>
<summary>Lake targets for the sequential sample (Bash)</summary>

```bash
roots=(
  Calculi.SSABridge.{Reflection.Checks,Dataflow.Checks,Fragments.Thms,Regions.Thms,Relational.Thms}
  SSA.{CalculiTranslations.Purity,CalculiTranslations.Thms,GradedIteration.Thms}
  SSA.LabelSyntax.{Thms,Ordinary.Thms,Translation.Thms}
  SSA.{ExpressionReflection,LexicalComparison,LexicalReflection}.Examples
  SSA.{SSASharing.Thms,SSAOrdinary.Paper.Thms,NativeEquations.Checks}
  SSA.IndexedKrishnaswami.{Checks,Strict.Checks}
  SSA.IndexedLambdaSSA.{Checks,Nested.Checks,Tiers.Surface.Checks,Tiers.Regions.Relational.Checks}
  SSA.IndexedLambdaSSA.Flat.{Checks,Faults.Checks,Infinite.Checks}
  SSA.IndexedParallel.Institution Proofs.SSA.IndexedParallel.Lower.Regression
  SSA.CalculusInstitution.{Examples,IndexedAmbient,Ordinary,Presented,Provability}
  SSA.CalculusInstitution.{KleisliImageModels,KleisliImageExamples}
  SSA.{InstitutionAtlas.Dispatch,FreydAction.Thms,FreydInstitution.Thms}
  SSA.StrongIndexed.{Tests,Closed.Thms,Isomorphism.Characterization}
  SSA.{ModelPurity.Checks,ModelPurity.Metalanguage.Checks,HigherEEC.ExpansionThms}
  SSA.{SequentialFoundations.Separation.Thms,Krishnaswami.Model.AnswerObject.Thms}
  SSA.UnconditionalConsequence.Checks
)
lake build --wfail "${roots[@]/#/+Silmaril.}"
```

</details>

Ten documentation clients were also checked individually. Use the first
Lean block in [named terms](../ssa-label-syntax.md),
[the generator](clients.md), [duality](current.md#eec-duality-and-purity),
[expression reflection](../ssa-expression-reflection.md),
[region reflection](../ssa-lexical-reflection.md) and
[Freyd actions](../ssa-freyd-action.md). Use the first two in
[named regions](../ssa-region-syntax.md) and the
[institution atlas](../ssa-institution-atlas.md).
Copy each block to its own file and run
`lake env lean -DwarningAsError=true Client.lean` after the build.
These checks sample the claims. They do not enumerate every constructor
or assertion in the notes.
