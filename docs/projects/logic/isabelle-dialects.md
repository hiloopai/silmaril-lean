# Isabelle/X with axioms in the signature or the model

Use [`Isabelle.Dialect.Thms`](../../../Silmaril/Logic/Isabelle/Dialect/Thms.lean)
to change object logics, transport proofs and compare their models.
Here X is an `Isabelle.Axioms` value. It chooses a set of well-typed
Pure sentences at **every** object signature. A declaration must remain
declared under every vocabulary extension. Two presentations can have
different declarations and prove the same judgments.

| Entry point in `Isabelle.Dialect` | Signature | Sentences | What determines consequence |
| --- | --- | --- | --- |
| `inst` | `sig A S` | Pure sentences at S | All interpretations at S satisfying A(S) |
| `pi` | `sig A S` | The same sentences | Existence of a Pure proof from A(S) and the premises |
| `modelInst` | S | Pure sentences and requirements on declarations | Pairs (B, M) with M satisfying B(S) |

The key identity is `assuming_iff`. Requiring the chosen label to include
A gives **exactly** the ordinary consequences of fixing A in the signature.
With only ordinary premises, `ordinary_iff` gives exactly base Pure
consequence. Every interpretation can choose the empty label.

## Transport a proof from Pure to HOL

Here the vocabulary grows from S to T and the dialect acquires
the [four HOL schemas](isabelle-institutions.md#the-isabellehol-fragment).
The conclusion holds in every model at T whose chosen declarations include
those schemas and whose interpretation satisfies the translated premises.
The [quotation guide](isabelle-quotations.md) shows how to construct
the typed sentences used here.

```lean
module
import Silmaril.Logic.Isabelle.Dialect.Thms

open Silmaril.Logic.Isabelle
open Silmaril.Logic.Institution.Metatheory (HolSig)

universe u

example {S T : HolSig} (k : S ≤ T) (Γ : Set (Pure.Sentence S)) (φ : Pure.Sentence S)
    (d : Derivation.Proof ((⊥ : Axioms).obj S) Γ [] [] φ.val) :
    (Dialect.modelInst.{u}.I.obj T).Entails
      (Dialect.assuming HOL.axioms (Pure.Sentence.map k '' Γ)) (.inl (φ.map k)) := by
  have hp := (Dialect.proof_iff ⊥ S Γ φ).mpr ⟨d⟩
  have changeSig := Dialect.extend (bot_le : ⊥ ≤ HOL.axioms) k
  exact Dialect.assuming_sound _ _ _ _ ((Dialect.pi.I.map changeSig).map_derives hp)
```

## Choose which changes of dialect are allowed

The [three diagrams](../../../Silmaril/Logic/Isabelle/Dialect/Defs.lean)
share the fixed-dialect rooms and calculi. Apply `.flat` to any diagram
to obtain a `LogicalSystem`, then `.toInst` for its models or `.pi` for
its deduction. The default is `raw`.

| Diagram | Index arrow A → B | Existing functor on institutions |
| --- | --- | --- |
| `raw` | A ≤ B at every signature | `Isabelle.family` |
| `deductive` | Every A-axiom has a premise-free B-proof at the same signature | `Derivation.deductiveFamily` |
| `translated` | A proof translation and a comorphism agreeing on global contexts and conclusions | `Derivation.Presented.toInstitutions` |

For raw inclusion, `hom_iff` characterizes an arrow (A, S) → (B, T)
by A ≤ B and S ≤ T. The latter extends the two declaration tables of
[`HolSig`](../logic-hol.md) by prefixes. Sentences retain their syntax.
Models reduce from T to S within B, then forget the extra axiom obligations.
`extend_forget` identifies this composite on underlying objects and arrows.
`satisfaction` equates truth before and after reduction.
`fixed_rooms` and `fixed_deduction` recover both original functors at A.

`proof_iff` identifies π-closure with inhabited proof trees. Global premises
are separate from local hypotheses. [`mapProof`](../../../Silmaril/Logic/Isabelle/Dialect/Trees.lean)
also transports trees under binders. Identity and composition hold as
equalities of trees, and at fixed vocabulary the action agrees with
`Derivation.proofFamily`.

`deductive_hom_iff` uses the order on [deductively generated theories](derivation-translations.md).
`proof_of_included` and `assuming_of_included` transport proof and ordinary
model consequence. For a syntax-changing translation d, the second part
of an arrow goes from Φᵈ(S) to T. A proof translation alone need not supply
a model reduct. `toIncluded` and `toTranslated` embed the default diagram
in the two larger ones. Their component corridors are identities.

## Read a declaration in a model

In [`AxiomFamily.Labelled`](../../../Silmaril/Logic/Institution/AxiomFamily/Labelled/Thms.lean)
the models form a full subcategory of the product of discrete labels with
base models. An interpretation only has to satisfy its chosen family's
instances at the current signature. Reduct preserves the whole label.
Stability and base satisfaction prove compatibility at the smaller signature.
Model arrows stay within a label. `tagFullyFaithful`, `range_tag`,
`tag_reduct` and `sat_tag` recover the exact fixed-label fibre.

* `.inl φ` asks whether the interpretation satisfies φ.
* `.inr A` asks whether A ≤ B for the model's label B.
* `declared I S T φ` asks whether φ belongs to B(T), using the least
  stable family containing that declaration. Translation changes the
  reading signature S and preserves the origin T. Stability only gives
  forward inclusion, so testing membership afresh at the target could
  change the answer.

Multiple requirements combine by their raw join (`queries_iff`). Given a
model of A and Γ, the requirement B follows from `assuming A Γ` exactly
when B ≤ A (`entails_query_iff`). With no such model, every conclusion
follows vacuously.

The [comparison](../../../Silmaril/Logic/Institution/AxiomFamily/Labelled/Comparison.lean)
uses the [institution of theories](../../../Silmaril/Logic/Institution/Theory.lean).
`encode` is a simple theoroidal comorphism. It sends (A, S) to the theory
generated by `.inr A` at S. A stronger requirement entails the weaker one,
which makes the signature map functorial. The reduct forgets the label.
Choosing A itself gives a section at each signature (`retag_untag`), hence
model expansion and reflection of ordinary consequence. This section
need not preserve the chosen label across a change of dialect.

## Where the distinctions matter

The [checked examples](../../../Silmaril/Logic/Isabelle/Dialect/Examples.lean)
use `Trueprop True` at the empty object signature.

* HOL proves it. The interpretation rejecting both Booleans refutes it
  in Pure. The standard HOL interpretation can choose either label.
  All ordinary sentences agree for these two choices, while the declaration
  query distinguishes them.
* HOL proves the padded form `(p ⟹ p) ⟹ p` of truth without declaring it.
  The resulting deductive arrow does not imply the raw requirement.
* Declaring only `q ⟹ Trueprop True` for a free proposition parameter q
  forces truth by universal validity. The calculus cannot derive truth
  from this declaration. `semantic_not_provable` and `incomplete` hold
  in every standard model universe.

`proof_theorems` and `model_theorems` identify the two sets of theorems
with deductive generation and its image under the
[Galois insertion](axiom-lattices.md#comparing-deductive-and-semantic-closure).
The [scope of Pure](isabelle-institutions.md#boundaries-and-sources) is
unchanged. The empty family is initial in the inclusion order. Its
institution is not initial among all institutions and comorphisms
(`Isabelle.pure_not_initial`).

## Recover the HOL sequent institution

In [`Dialect.HOL`](../../../Silmaril/Logic/Isabelle/Dialect/HOL.lean),
let A be `Logics.HOL.axioms`, the [enlarged HOL presentation](isabelle-hol.md#what-the-theory-presents).
There are two ways to recover the [native sequent institution](isabelle-logics.md#hol-sequents)
over **all** `HolSig` signatures and extensions.

* Fix A in the signature and restrict sentences to the image of
  `Isabelle.HOL.translate`. This gives `Logics.HOL.fragment`.
  `fromNative_eq` factors the map into the total institution through
  `Logics.HOL.fragmentIso.hom`, image inclusion and `fixed A`.
  `fixed_sentence` and `fixed_reduct` identify the action of each
  vocabulary extension.
* Use the same image sentences as ordinary sentences and keep the full
  subcategory of models with label **equal to A**. This gives
  `labelledFragment`. The [inverse model functors](../../../Silmaril/Logic/Institution/AxiomFamily/Labelled/Fibre.lean)
  remove and restore A. `labelledIso` composes this identification with
  the original sequent isomorphism. `map_reduct` and `map_sentence`
  verify that extensions act by the ambient labelled maps.

```lean
module
import Silmaril.Logic.Isabelle.Dialect.HOL

open CategoryTheory Silmaril.Logic.Isabelle
universe u

noncomputable example : Logics.HOL.native.{u} ≅ Dialect.HOL.labelledFragment.{u} :=
  Dialect.HOL.labelledIso
```

A **lower bound** on the label still recovers sequent consequence
(`Dialect.hol_iff`). Whenever there is a standard HOL model, the reduct
under that requirement is noninjective (`required_reduct_not_injective`).
The same interpretation can choose A or its deductive closure. Only the
latter declares the Pure tautology `q ⟹ q` for a free proposition
parameter q. On the exact fibre the reduct agrees with the isomorphism
(`labelledIso_mod`). The full Pure language also contains sentences
outside the sequent image, including a bare proposition parameter.

## A dialect change that loses a resource model

The [ILL example](../../../Silmaril/Logic/Isabelle/Dialect/ILL.lean)
uses one vocabulary and two rule sets. In `Isabelle.Logics.ILL`,
`Restricted.axioms` omits `context4b`. Adding it gives the
[literal release](isabelle-ill.md) `axioms`. The resulting `inclusion`
preserves proof and model consequence for arbitrary premises. Neither
kind of consequence reflects back across the arrow.

Take the encoded object sequent `⊢ 0`. The literal rules prove it.
In the restricted token model the empty antecedent supplies the unit,
while additive zero denotes the empty set. Its Pure expansion therefore
refutes the sequent. By satisfaction, it cannot be the reduct of any
literal model. `literal_inhabited` shows that the literal room has models.
At the same vocabulary, `requirement_separation` gives the sequent under
the literal requirement and refutes entailment under the restricted one.

```lean
module
import Silmaril.Logic.Isabelle.Dialect.ILL

open Silmaril.Logic.Isabelle

example : Dialect.ILL.resource Logics.ILL.tokens ∉
    Set.range (Dialect.inst.{0}.I.map Dialect.ILL.inclusion).mod.obj :=
  Dialect.ILL.resource_outside_range Logics.ILL.tokens
```

This failure of expansion concerns a **change of dialect**. The
`Ground.fromNative` maps from rule-closed theories into each fixed
dialect are still model-expansive. The sequent is an ILL judgment, so
its derivation does not establish a contradiction in Pure.

## Native logics and abstract constructions

Import [`Dialect.Native`](../../../Silmaril/Logic/Isabelle/Dialect/Native.lean)
for the following comparisons.

* `viaDialect` composes a native comorphism with `fixed` and `encode`,
  preserving model expansion whenever the native map has it.
* `hol_iff` preserves and reflects standard HOL sequent consequence under
  the [native HOL requirement](isabelle-hol.md#what-the-theory-presents).
  See the [sequent image](isabelle-logics.md#hol-sequents) and
  [Lem translation](lem-isabelle.md).
* `ground_proof_iff` and `ground_model_iff` both recover native deduction
  for [injectively coded judgments](isabelle-ground.md) at the ground
  signature. `groundChange` lifts code-preserving rule maps. These results
  concern the image and rule-closed theories. Independent semantics such
  as [modal frames](isabelle-modal.md) require their own comparison.

In `Dialect.Examples`, `viaFOL` composes the
[IFOL → FOL → ZF](isabelle-fol-zf.md) rule inclusions with a vocabulary
extension. `ifol_to_zf` transports an IFOL proof to semantic consequence
under the ZF requirement. Each translated premise is a whole sequent.

[`IndexedLogic`](../../../Silmaril/Logic/Institution/Grothendieck/Logic/Thms.lean)
adds deduction to the existing [Grothendieck construction](../../../Silmaril/Logic/Institution/Grothendieck/Basic.lean).
`piFamily` is functorial in logic translations. Soundness gives natural
maps to [semantic π-institutions](../../../Silmaril/Logic/Institution/Pi/Defs.lean)
on the diagram (`comparisons`) and on the total logic (`Dialect.comparison`).
Reindexing is functorial and conservative. `graph_institutions` identifies
the reindexing along [Hets paths](../../../Silmaril/Logic/Institution/Hets/LogicGraph.lean)
with the local graph. `AxiomFamily.flat_eq` factors the raw room functor
through local presentations and their generated theories.

The total signature object and arrow levels are the respective maxima
of the index and fibre levels. The labelled construction uses small
signatures, arrows and sentences with independent model levels. For
Isabelle these model levels are both `u + 1`. Raw and deductive signatures
and arrows are small. The full translation category has levels `u` and
`u + 1`. The default proof π-institution is independent of `u`.

The underlying definitions follow [Mossakowski, Def. 3.1](https://doi.org/10.1007/3-540-45687-2_49),
[Mossakowski, Diaconescu and Tarlecki, §§3–4](https://doi.org/10.1007/s11787-009-0005-2)
and [Goguen and Roşu, §5](https://doi.org/10.1007/s001650200013).
See [references.bib](../../../references.bib) for artifact hashes.

## Verify

```sh
make check CHECK_TARGETS='+Silmaril.Logic.Isabelle.Dialect.Audits'
lake env leanchecker --fresh Silmaril.Logic.Isabelle.Dialect.Audits
```
