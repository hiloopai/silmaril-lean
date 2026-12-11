# Isabelle proof translations and deductive inclusion

Can one replace the axioms of an Isabelle object logic by **proofs** in another?
For the [Pure fragment](isabelle-institutions.md), yes. On fixed syntax it suffices
to prove each source axiom in the target with no premises or local assumptions.
Substitution then works in every derivation, including under binders. For example,
write `t` for `Trueprop Tm.truth`. The single axiom `(t ⇒ t) ⇒ t` is absent
from the four HOL schemas, yet it translates to a proof in HOL. HOL proves
strictly more.

Import [`Silmaril.Logic.Isabelle.Derivation`](../../../Silmaril/Logic/Isabelle/Derivation.lean).
The names below are in `Silmaril.Logic.Isabelle.Derivation` unless qualified.

## Three kinds of arrow

| Domain | What an arrow supplies | What it determines |
| --- | --- | --- |
| `Isabelle.Axioms` | Pointwise inclusion of the declared sentences | The original institution comorphism and a rule-preserving tree map |
| `Deductive` | Inclusion of provable judgments on the same syntax | A unique arrow in this preorder and a canonical institution comorphism |
| `Presented` | A witness translation and an agreeing institution comorphism | An action on individual trees, syntax, contexts and models |

The ambient proof category is the existing [`Consequence.WSys`](../../../Silmaril/Logic/Consequence/Translation/Defs.lean).
An arrow maps contexts, conclusions and witnesses. Its composition applies those
three maps in sequence. The existing
[`DerivationSystem.Hom`](../../../Silmaril/Logic/Consequence/Derivation/Defs.lean)
maps individual rules to rules. Witness maps can replace one inference with a whole proof.

[**Proofs.**](../../../Silmaril/Logic/Isabelle/Derivation/Defs.lean) `Pure.Derives`
is a proposition. Lean identifies its proofs, so it cannot record which rule
was used. `Proof E P Γ H p` is a type of trees with the same natural deduction
rules. `E` contains global axioms, `P` additional global premises, `Γ` bound
object types and `H` local hypotheses. Axiom and premise leaves are distinct
even for a sentence in both sets. Formation and membership evidence are
proof-irrelevant. `Proof.nonempty_iff` proves both directions of

```text
Nonempty (Proof E P Γ H p)  ↔  Pure.Derives (E ∪ P) Γ H p
```

[`Proof.bind` and its laws](../../../Silmaril/Logic/Isabelle/Derivation/Thms.lean)
allow a signature extension and two assignments of closed deductions, one for
each kind of leaf. All other rules are replayed. `bind_id` and `bind_bind` are
equalities of trees. A `Replacement A B` supplies a premise-free tree for every
typed source axiom at every signature. Its translation keeps additional premises
as premises. Its composition substitutes trees, and `Replacement.lift_comp`
proves composition also agrees in `Presented`.

[**Concrete models.**](../../../Silmaril/Logic/Isabelle/Derivation/Translation/Defs.lean)
A `Presented.Hom` pairs the witness arrow with a natural institution comorphism.
On global judgments they must agree on the signature, the direct image of the
premise set and the translated sentence. The witness map also acts on local
contexts. The institution has no independent translation of these contexts.
`Presented.Hom.logicMap` recovers a logic comorphism.

The [lifted functor](../../../Silmaril/Logic/Isabelle/Derivation/Translation/Thms.lean)
is faithful and injective on objects. The following are equalities of functors,
so they cover compositions as well as objects.

```text
liftedFamily ⋙ Presented.toProofs        = proofFamily
liftedFamily ⋙ Presented.toInstitutions  = Isabelle.family
toDeductive ⋙ deductiveFamily            = Isabelle.family
proofFamily ⋙ WSys.erase                 = toDeductive ⋙ erasedFamily
```

For [same-syntax inclusions](../../../Silmaril/Logic/Isabelle/Derivation/Institution/Thms.lean),
soundness supplies the semantic component. Every target model satisfies the
source axioms. The reduct keeps the underlying object and arrows, and satisfaction
is unchanged. For arbitrary witness maps the reduct is additional data.

## What gets larger

[`Included A B`](../../../Silmaril/Logic/Isabelle/Derivation/Lattice/Thms.lean)
is the pointwise order on the repository's `Consequence.System Context Formula`.
It ranges over **all** signatures, premise sets, bound contexts, local hypothesis
lists and conclusions. Each of the following characterizes it.

- Every judgment of `Isabelle.logic A` with arbitrary global premises holds in `Isabelle.logic B`.
- `A ≤ closure B`. The reverse implication uses `Pure.Derives.map_cut`.
- A `Replacement A B` exists. Extracting an assignment from mere derivability
  uses classical choice. Translation with given trees requires no proof search.
- There is a witness translation with identity maps on contexts and conclusions.
  There is also such an arrow in `Presented`.
- `generated A ≤ generated B`.

Raw inclusion always suffices. The larger relation adds **arrows on the same
presentations**. Distinct presentations may imply one another.
[`ClosedTheory`](../../../Silmaril/Logic/Isabelle/Derivation/Lattice/Defs.lean)
represents the resulting equivalence classes by deductively closed families.
`generated_eq_iff` characterizes equality by mutual inclusion and `generated_val`
shows every closed family is represented. This makes no cardinality claim
about the lattice, proofs or models.

The closure uses `Metatheory.ER.closure` for the base Pure logic at each
signature. Signature translation preserves it. Its Galois insertion gives a
complete lattice with arbitrary meets by intersection and joins by closing
the union. Bottom consists of Pure theorems. `generated_sSup` gives preservation
of arbitrary joins from the raw lattice. `judgmentEmbedding` identifies the
order with inclusion of complete judgment relations. The intersection formula
is for **closed axiom families**.

[`included_iff_fibers`](../../../Silmaril/Logic/Isabelle/Derivation/Lattice/Fibers.lean)
identifies this order with inclusion in every existing `Theory.Fiber` when
models are [deductively closed theories](../../../Silmaril/Logic/Institution/Syntactic/Thms.lean).
For standard models, `Included.semantic_fiber` gives the forward implication.

The [comparison with semantic closure](axiom-lattices.md#comparing-deductive-and-semantic-closure)
gives a Galois insertion between the two closed lattices.
`Isabelle.deductiveFamilyIso` factors `deductiveFamily` through that insertion
up to natural isomorphism. Import
[`Silmaril.Logic.Isabelle.Institution.AxiomLattice.Thms`](../../../Silmaril/Logic/Isabelle/Institution/AxiomLattice/Thms.lean)
for this comparison.

## Separating examples

The [proof examples](../../../Silmaril/Logic/Isabelle/Derivation/Examples.lean)
use the following distinctions.

- Padded and ordinary truth are interderivable. Their raw intersection is empty,
  so taking deductive closure can fail to preserve a meet. A model accepting
  every Boolean separates either theory from HOL.
- `liftPadding` sends `p` to `(p ⇒ p) ⇒ p`, translates global premises by
  the same map and keeps the local context. A parameter becomes an implication.
  This lifts the comorphism in the Pure initiality counterexample. Composing
  it with the arrow into HOL gives a second, distinct translation.
- `reuseTruth` inserts a rule at each axiom leaf. Erasure hides the difference
  from the identity. The lattice compares existence of proofs and does not
  order individual proof trees.
- Sending `p` to `p ⇒ p` preserves derivability. No matching concrete
  comorphism exists. The target validates the image of a free proposition
  parameter, while every possible reduct fails to validate that parameter.

[**Equal standard models can hide a strict proof inclusion.**](../../../Silmaril/Logic/Isabelle/Derivation/Lattice/Examples.lean)
Consider the axiom `P ⇒ t` with free proposition parameter `P`. Universal
validity lets us set `P` to true, so this admits exactly the models of `t`.
Deduction in this fragment keeps free parameters fixed. With `P` false, a
rejecting judgment satisfies the conditional at that valuation and falsifies
`t`. `Pure.Derives.sound_at` therefore rules out a deduction of `t`.
The conditional presentation is incomplete for the standard models. This
argument concerns the stated rules, which omit schematic instantiation.

## Try it

```lean
module

import Silmaril.Logic.Isabelle.Derivation.Examples
import Silmaril.Logic.Isabelle.Derivation.Lattice.Examples

open CategoryTheory Silmaril.Logic.Isabelle
open Derivation

example {A B : Axioms} (r : Replacement A B) :
    Presented.mk.{0} A ⟶ Presented.mk B := r.lift

example : generated Derivation.Examples.paddedTruth < generated HOL.axioms :=
  Derivation.Examples.strict

example : ¬ (logic.{0} Derivation.Examples.conditionalTruth).Complete :=
  Derivation.Examples.conditional_incomplete
```

Run the examples, [transitive axiom audit](../../../Silmaril/Logic/Isabelle/Derivation/Audits.lean)
and original institution checks with the pinned toolchain.

```sh
make check CHECK_TARGETS='+Silmaril.Logic +Silmaril.Logic.Isabelle.Derivation.Audits +Silmaril.Logic.Isabelle.Institution.Audits'
```

The trees cover the Pure fragment and the given axiom presentations. Importing
and replaying external Isabelle proofs, handling schematic instantiation and
proving soundness for further object rules remain separate tasks.
