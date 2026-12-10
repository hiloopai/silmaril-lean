# Isabelle object logics and their native institutions

The reference is Paulson's [*Isabelle's Logics*](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026/doc/logics.pdf)
of 24 October 2026. The preface (pp. 1–2) names thirteen object logics.
Chapters 2, 3 and 5 describe HOL, LK and CTT. Chapter 4 describes
sequent infrastructure. FOL and ZF have a separate manual. The preface
also names CCL, LCF, HOLCF, Cube, T, S4, S43 and ILL. The arithmetic,
datatypes, Cantor proof and CTT choice proof are developments within
these logics. Pure is the common framework.

For a raw family `A : Isabelle.Axioms`, the unfolded object in `CoIns`
is `Isabelle.family.obj A`. Its room functor is `Isabelle.rooms A`.
[Semantic closure](axiom-lattices.md) determines when an inclusion becomes
invertible. Comparing a native institution additionally requires a map of
signatures, a translation of sentences, a model functor in the opposite
direction and the satisfaction law.

## Look up a logic

[Catalogue.Defs](../../../Silmaril/Logic/Isabelle/Logics/Catalogue/Defs.lean)
lists the thirteen release entries in `manual`. For `n : Catalogue.Name`,
`n.axioms` is the individual development's presentation and `n.inst` is
its image under `Isabelle.family`. The catalogue also indexes companions
and parameterized variants. For example, `.s43` names the **released**
rules. Choose `.s43Guarded` for the comparison with S4.3 frames.
Import `Catalogue.Thms` to use all the institutions without the
[Isabelle quotation grammar](isabelle-quotations.md). Each surface
backend is a separate import.

```lean
module
import Silmaril.Logic.Isabelle.Logics.Catalogue.Thms

open CategoryTheory Silmaril.Logic.Isabelle.Logics
open Catalogue (Name)

universe u

example : Name.s43.axioms = S43.axioms := rfl
example : Name.s43Guarded.inst.{u} = S43.Guarded.inst.{u} := rfl

noncomputable example (n : Name) :
    (Name.comparison.{u} n).native ≅ (Name.comparison.{u} n).fragment :=
  n.comparison.iso

example : ¬ IsIso S43.fromGuarded.{u} := Catalogue.s43_not_isIso
```

For every entry [the comparison](../../../Silmaril/Logic/Isabelle/Logics/Catalogue/Thms.lean)
has the following properties.

* `Name.effective` exhibits an axiom that excludes a base Pure model
  and proves that the entire family has a model **at that same signature**.
  Its semantic closure lies strictly between the base closure and the top
  family (`pure_lt`, `closure_lt_top`). A bare proposition parameter
  remains outside the closure even if every object sequent is provable.
* For `e := n.comparison`, `e.iso.hom ≫ e.embed = e.fromNative`.
  The first arrow has a two-sided inverse. The composite expands every
  native model and preserves and reflects consequence from arbitrary
  global premises (`e.entails_iff`). Neither the composite nor the second
  arrow is invertible. The sections below specify the restrictions.
* `e.dialect_iff` gives the same consequence in the
  [model-labelled Isabelle/X institution](isabelle-dialects.md) when the
  premises require that the chosen declarations include `n.axioms`.
  `Name.closedIso` identifies the full object up to isomorphism with the
  institution of its semantic closure via the deductive lattice.

## Coverage and native semantics

In the table, theory paths are relative to the pinned release's
[`src/`](https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src).
Each linked guide identifies the transcribed rules, tests and omissions.
The generic comparison for HOL and HOLCF uses native sequent semantics.
For the other entries it uses the independent finite inference rules and
their closed theories. The last column records **additional** comparisons
with independently specified proof systems or concrete models.

| Entry | Source | What is verified |
| --- | --- | --- |
| [HOL](isabelle-hol.md) | `HOL/HOL.thy` | Standard full-function models and HOL sequents at every signature. Isomorphism on the sequent image. |
| [FOL](isabelle-fol-zf.md) | `FOL/IFOL.thy`, `FOL/FOL.thy` | Single individual sort. Exact proof transfer both ways on the UFOL natural-deduction image, including open sequents and external assumptions (`FOL.nd_pure_iff`). Tarski satisfaction at every assignment. |
| [ZF](isabelle-fol-zf.md) | `ZF/ZF_Base.thy` | Membership formulas agree in expanded native set models. On a nonempty carrier, named operations exist iff the semantic ZF schemes hold (`ZF.algebra_iff`). This uses arbitrary predicates. Finite formula instances alone give no such converse. |
| [LK](isabelle-lk.md) | `Sequents/LK0.thy`, `Sequents/LK.thy` | UFOL image isomorphism modulo elementary equivalence. LK, LK0 and native natural deduction agree on description-free first-order end sequents without local Pure premises or external proof assumptions. The ordered object antecedent and succedent are unrestricted. |
| [ILL](isabelle-ill.md) | `Sequents/ILL.thy` | Every object sequent is provable. Auxiliary context and promotion judgments have exact decision criteria. No native resource model agrees on all sequents. |
| [T](isabelle-modal.md) | `Sequents/T.thy` | Propositional object sequents over reflexive frames. Strong completeness for global sequent premises. |
| [S4](isabelle-modal.md) | `Sequents/S4.thy` | The same comparison over reflexive, transitive frames. |
| [S43](isabelle-modal.md) | `Sequents/S43.thy` | Unrestricted π rules prove every object sequent. Each nonempty Kripke frame disagrees on the empty sequent. |
| [CTT](isabelle-type-theories.md) | `CTT/CTT.thy` | Unannotated lambdas and `trans_red` yield `0 : F`, where `F` is the empty type. No corridor in either direction to native MLTT can match that membership sentence. Type shapes remain distinguishable. |
| [Cube](isabelle-type-theories.md) | `Cube/Cube.thy` | Base rules outside the locales. Pure β-equality allows subject expansion. Native typed equations agree on pairs of independently well-typed terms. |
| [CCL](isabelle-ccl-lcf.md) | `CCL/CCL.thy` | Exact proof comparison for closed-program evaluation and termination. Equality in the expanded operational model is contextual equivalence. Order and equality are also complete for regular data on a finite graph. |
| [LCF](isabelle-ccl-lcf.md) | `LCF/LCF.thy` | Sorted programs in pointed ω-cpos with continuity, strict sums and admissible fixed point induction. Pure proves leastness below every pre-fixed point. CCL and LCF agree on the shared recursive truth expressions. |
| [HOLCF](isabelle-holcf.md) | `HOL/HOLCF/` | A pointed domain, its continuous endomaps and least fixed point. All admitted models at the instance signature have the native interpretation. Sequent-image isomorphism across signatures. |

### Companions and changes of logic

| Catalogue selection | Scope and reason for the separate object |
| --- | --- |
| `.ifol` | Omits the classical rule. A two-world intuitionistic countermodel separates it from FOL. |
| `.lk0` | Omits LK's `monotonic` and `left_cong`. A derivation with an external premise separates LK from LK0. |
| `.illRestricted` | Omits `context4b`. Sound in separation models. Complete for end sequents of atoms and tensor without external assumptions. |
| `.s43Guarded` | Requires an active formula at the final π step. Strong sequent completeness over reflexive, transitive, weakly connected frames. |
| `.cttProfile w red` | `w` records lambda domains, `red` enables `trans_red`. The release uses `false true`. Annotated rules validate the set interpretation. The common judgment fragment compares to universe-free extensional MLTT. |
| `.cttFixed D w red` | Restricts abstraction to a fixed closed domain `D`. Restoring that domain preserves and reflects restricted proofs. |
| `.cubeProfile c p` | All eight corners, each with `.source` or `.typed` conversion. `.cube` selects `.stlc .source`. Only `.typed` reflects arbitrary native PTS typing (`Cube.pts_iff`). |

The [inclusion proofs](../../../Silmaril/Logic/Isabelle/Logics/Catalogue/Inclusions.lean)
show that the comparisons commute with the translations of native rules.
Noninvertibility for IFOL → FOL, FOL → ZF, CCL or LCF, LK0 → LK and the
ILL, S43, fixed-domain CTT and typed Cube inclusions follows from
separating native judgments. For LK the proof compares **consequences
with premises**. HOL → HOLCF has its own `HOLCF.native_square` and a
countermodel with the wrong fixed point. Adding the supported HOL schemas
to the four-rule theory or the derived HOLCF rules to the domain laws
leaves the corresponding model classes unchanged.

T, S4 and guarded S4.3 have strictly increasing sequent theorem sets.
That hierarchy does not give raw inclusions of all auxiliary rules.
`Modal0.observationIso` compares proper Pure models with nonempty Kripke
models up to agreement on global sequents. For the released rules, see
the stock Isabelle replays for [S43](isabelle-modal.md#literal-s43-replay),
[ILL](isabelle-ill.md#reproduce-the-difference) and
[CTT and Cube](../../../tests/isabelle/type-theories/).

## HOL sequents

The [HOL comparison](../../../Silmaril/Logic/Isabelle/Logics/HOL/Thms.lean)
takes `Isabelle.HOL.Native.theory` as `Logics.HOL.axioms`. This is the
[interpreted HOL rule fragment](isabelle-hol.md#what-the-theory-presents),
including the supported description and choice principles. Its canonical
inclusion from the original four-schema presentation is invertible
(`Isabelle.HOL.Native.inclusion_isIso`).

The independent [standard HOL institution](../../../Silmaril/Logic/Institution/Metatheory/HOL.lean)
has typed sequents `H ⊢ p` as sentences. The comparison uses the identity
on signatures. It sends the whole sequent to one Pure implication chain
over Trueprop, so the local hypotheses and conclusion have the same
valuation. Currying in the chosen enumeration of the finite hypothesis
set is injective. Decoding recovers that set and the conclusion.

The reduct forgets the judgment interpretation. Every object model
expands uniquely by interpreting the judgment as Boolean truth. This
proves the satisfaction law and both inverse identities, including on
model arrows. Signature extensions commute with the maps.

In `Isabelle.Logics.HOL` the factorization is

```text
native ── fragmentIso.hom ──▶ fragment ── inclusion ──▶ inst
```

* `fragment` retains all signatures and model categories, and restricts
  sentences to the image of `Isabelle.HOL.translate`.
* `fragmentIso` is a two-sided isomorphism of institutions.
* The composite equals the original sequent comorphism followed by the
  inclusion of the extra schemas (`fromNative_eq`). It preserves and
  reflects semantic consequence for arbitrary global premises (`entails_iff`).
* A bare Pure proposition parameter lies outside the image.
  `fromNative_not_isIso` rules out an inverse for this specific
  comorphism into the full language.

No proof-calculus completeness, equivalence of the entire theorem
provers or formalization of all HOL libraries is assumed.

## Ground rule instances

The [ground rule API](isabelle-ground.md) gives a different comparison.
It encodes whole native judgments at a fixed typed signature, proves exact
derivability and compares closed native theories to canonical Pure models
on the image language. Independent concrete semantics requires its own
local soundness proof. The isomorphism for that semantics uses only
the judgment truth sets realized by those models, with only identity
model arrows. The closed theories can have additional observations. A
comparison on this basis does not assert concrete completeness or a
translation of arbitrary Pure formulas into object syntax. Rule instances
are grounded after specifying arities, scopes and context restrictions.
There is no general Isabelle elaborator or higher-order matching algorithm
in this construction. The common numeric signature by itself does not
align the codes of unrelated calculi.

## References and checks

The [Isabelle2026 source archive](https://www.cl.cam.ac.uk/research/hvg/Isabelle/dist/Isabelle2026.tar.gz)
identifies revision [`096842708b28`](https://isabelle.in.tum.de/repos/isabelle/file/096842708b28/src).
Its `doc/logics.pdf` matches the linked PDF byte for byte.

| Artifact | SHA-256 |
| --- | --- |
| `logics.pdf` | `143dcaf3a76460551252d937c45624c5443b876e457a7b55d50c59221051a3c4` |
| `Isabelle2026.tar.gz` | `87941c6111a3a1bca585e3d8c68959882f2141c2baa3d33a699fc554f8008104` |

The [logic graph registrations](../../../Silmaril/LogicGraph/Consequence/Isabelle/Catalogue/Defs.lean)
include the full objects, both directions of the fragment isomorphism,
the model-expansive comparison and the canonical inclusions.

The [catalogue audit](../../../Silmaril/Logic/Isabelle/Logics/Catalogue/Audits.lean)
checks the ordered list of families and institutions, the individual
fragment isomorphisms, the theorem dependencies and the absence of
optional quotation frontends. Run it on its own to check compatibility
without these frontends.

```sh
lake build --wfail +Silmaril.Logic.Isabelle.Logics.Catalogue.Audits
lake build --wfail +Silmaril.LogicGraph.Consequence.Isabelle.Defs
```
