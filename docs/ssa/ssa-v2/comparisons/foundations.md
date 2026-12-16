# Sequential foundations

[Neel Krishnaswami](../../../../../NOTICES/KrishnaswamiSSA/README.md), *ssa-v2*,
`80df7eaef18731316a51ccf036a32b6eb662b033`. Section numbers refer to
`notes/proofs.md`. The [sequential checklist](../sequential.md) also uses
`notes/lambda-iter-and-eec.md` §§1, 5, 7. Results in the middle column are
Krishnaswami's, under `SSA`. The last column distinguishes the new
[SequentialFoundations](../../../../../Silmaril/SSA/SequentialFoundations/Thms.lean) API from other Silmaril results.

## Categories

The base has chosen cartesian products and stable finite sums. No monad,
closure of the base, faithfulness of pure maps or interchange between
arbitrary computations is required.

Claim | Pinned proof or hypothesis | Silmaril comparison
---|---|---
§1.1, (R), (F1–3) | [IndexedFreyd](../../../../../Silmaril/SSA/Krishnaswami/Cat/IndexedFreyd/Thms.lean) assumes contravariant `reidx` preserving `pure`. Left unit substitutes a value, right unit returns the last variable. `bind_assoc` weakens the last continuation along the first projection, `reidx_bind` changes its parameter only. | [Fibre](../../../../../Silmaril/SSA/SequentialFoundations/Fibre/Thms.lean) has arrows `K.Hom (Γ ⊗ A) B`. `sequence` discards the old A between steps. `reindex_id`, `reindex_comp` prove equality of functors.
§§1.1–1.2, (F4), (F4a–d), (F6) | [Distributive](../../../../../Silmaril/SSA/Krishnaswami/Cat/Distributive/Thms.lean) and K both use branch β and joint uniqueness, with a unique empty branch. In K, `reidx_case`, `case_bind_wk`, `lift_inl_case`/`lift_inr_case`, `case_eta` derive change of parameter, sequencing, substitution and reconstruction. `pure_snd_bind` drops the repeated input. | `sumColimit`, `zeroInitial` give the universal properties in each fibre with **pure** injections.
§§1.3–1.4 | [Freyd](../../../../../Silmaril/SSA/Krishnaswami/Cat/Freyd/Thms.lean) assumes category and pure functor laws (C1–2), separate action functoriality, agreement with pure maps, naturality in the parameter, unit and associator (A1–5), and pure coproduct injections (S). [toIndexed](../../../../../Silmaril/SSA/Krishnaswami/Cat/FreydToIndexed/Part1/Thms.lean) precomposes by J, duplicates the context before the action and distributes before copairing. `act_comp_J_snd`, `comp_eq_bind`, `act_eq_bind` recover projection, composition and action. | [includePure](../../../../../Silmaril/SSA/SequentialFoundations/Action/Thms.lean) satisfies native `FreydCategory` with identity tensor and unit comparisons. `actRight` conjugates by symmetry, `pure_central` proves both exchanges. [preservesSums](../../../../../Silmaril/SSA/SequentialFoundations/Coproducts/Thms.lean), `sumIso_inl`/`sumIso_inr` and `action_preserves_pair` yield `DistributiveFreydCategory`.
§§1.5–1.6, (F5), (E1–4) | [ElgotFreyd.dagger_tilde](../../../../../Silmaril/SSA/Krishnaswami/Cat/FreydToIndexed/Thms.lean) uses ordinary strength. `hat` carries the parameter on feedback, `tilde` also on exit. `toIndexed` proves reindexing, unfolding, sequencing at exit, codiagonal and uniformity for a value map of state that may depend on the parameter. | [nativeStrong](../../../../../Silmaril/SSA/SequentialFoundations/Iteration/Thms.lean) transports all five ordinary laws to Mathlib's selected sums. `iterate_feedback` recovers the indexed iterator using the [fixed-base inverse](../../../../../Silmaril/SSA/Krishnaswami/Cat/FreydEquiv/Thms.lean). No derivation of strength from the other laws is claimed.

## Models

Claim | Pinned proof or hypothesis | Silmaril comparison
---|---|---
§8.1 | [Model](../../../../../Silmaril/SSA/Krishnaswami/Cat/Model/Defs.lean) takes hom objects and composition natural in Γ. Binary pairs and copairs, terminal and initial maps, currying and cocurrying satisfy β and uniqueness in every context. `reidx_pair`, `reidx_copair`, `reidx_cur`, `reidx_cocur` and their composition laws follow. Sums in Γ use base distributivity. | [enriched](../../../../../Silmaril/SSA/SequentialFoundations/Enrichment/Thms.lean) gives Mathlib enrichment. `homComp_apply` and `homComp_unique` recover composition on all generalized elements. `Context`, `pull`, `atUnit` relate precomposition to the ordinary copower adjunction.
§§8.2–8.3 | [Kd](../../../../../Silmaril/SSA/Krishnaswami/Cat/Model/Thms.lean) sequences by postcomposing a cocurried continuation. `Kl` precomposes a curried continuation. [ElgotModel](../../../../../Silmaril/SSA/Krishnaswami/Cat/Elgot/Defs.lean) adds two iterators. Duality reverses arrows, swaps products/sums, powers/copowers, I/R and iterators. `dual_dual` recovers the model. | `realizeFullyFaithful`, `realize_pull` identify fibre maps naturally with contextual arrows between chosen copowers of I or, in reverse, powers of R. Apply the native action above to either calculus. [StrongIndexed](../../../../../Silmaril/SSA/StrongIndexed/Thms.lean) recovers KD and KL from their respective strong monads.
§§8.4–8.6 | [vty, cty, interpV, interpC](../../../../../Silmaril/SSA/Krishnaswami/EEC/Sem/Thms.lean) use hom for linear function values, I for the empty stoup, the indicated object for a live stoup and independent direct/label primitives. `retCopow` and `labCopow` fold sums, including zero. [interpV_subst, interpC_subst](../../../../../Silmaril/SSA/Krishnaswami/EEC/SemSubst/Thms.lean) precompose with the value environment, `interpC_ssubst` composes computations. | `comparison_unique` fixes the isomorphism by coevaluation. `emptyForm` and [toK/ofK](../../../../../Silmaril/SSA/Krishnaswami/Cat/Elgot/Defs.lean) give both stoup bijections. [KForm](../../../../../Silmaril/SSA/Krishnaswami/Cat/KForm/Thms.lean) and [Elgot](../../../../../Silmaril/SSA/Krishnaswami/Cat/Elgot/Thms.lean) preserve identities, sequencing, reindexing, cases, injections, cocurrying, pure return and iteration. Dualizing reverses sequencing and gives evaluation and fix.
§§8.7–8.9 | [sound_val, sound_cmp](../../../../../Silmaril/SSA/Krishnaswami/EEC/Sound/Thms.lean) require `I.Validates U` on **both** uniformity rules. [validates_pure](../../../../../Silmaril/SSA/Krishnaswami/EEC/Purity/Thms.lean) supplies it for syntactic purity. [interpV_dual_eq, interpC_dual_eq](../../../../../Silmaril/SSA/Krishnaswami/EEC/DualSem/Thms.lean) transport contexts and types, swapping stoup and result. | [ModelPurity.validates_iff_included](../../../../../Silmaril/SSA/ModelPurity/Uniformity/Thms.lean) permits the semantic condition for a fixed interpretation. In [Fragments](../../../../../Silmaril/SSA/Krishnaswami/Trans/Fragments/Thms.lean), `interpC_E`, `kl_toCmp`, `kr_toCmp` give heterogeneous agreement with KD, KL labels and KL regions. The `_eqToHom` versions expose the transports. No identification of the two primitive maps is needed.
§§8.10, 11.3 | [Alg.Pres](../../../../../Silmaril/SSA/Krishnaswami/Model/Alg/Part1/Thms.lean) descends through a quotient of the free algebra by equality in every solution. A section of the quotient gives the algebra action. [KleisliModel](../../../../../Silmaril/SSA/Krishnaswami/Model/KleisliModel/Thms.lean) pairs the algebra model with its dual. `exists_elgotModel` transports iteration on both sides for any strong Elgot monad on types. [interp_direct, interp_label_reg, interp_label_lbl](../../../../../Silmaril/SSA/Krishnaswami/Model/KleisliFragments/Defs.lean) commute with transport. For a common primitive, both [instruction comparisons](../../../../../Silmaril/SSA/Krishnaswami/Model/KleisliFragments/Thms.lean) recover it. | **Correction by Krishnaswami.** The free objects are identified by isomorphism. [copowerIso, powerIso](../../../../../Silmaril/SSA/SequentialFoundations/Algebras/Thms.lean) exhibit both components at any Γ. [SetAlgebras](../../../../../Silmaril/SSA/StrongIndexed/SetAlgebras/Thms.lean) proves small completeness and cocompleteness. [existsUnique_strength](../../../../../Silmaril/SSA/StrongIndexed/SetAlgebras/Strength.lean) adds existence to the pinned pointwise formula.
§11.1 | [Rel.Run](../../../../../Silmaril/SSA/Krishnaswami/Model/Rel/Defs.lean) collects finite exits. [relEquiv_iter](../../../../../Silmaril/SSA/Krishnaswami/Model/RelMonad/Thms.lean) agrees with powerset reachability. [relElgot](../../../../../Silmaril/SSA/Krishnaswami/Model/RelEEC/Thms.lean) transports this iterator twice. [map_interp, map_interpL](../../../../../Silmaril/SSA/Krishnaswami/Model/Transport/Thms.lean) require iterator preservation. `TypeModel.not_inl_eqv_inr` and `not_inl_ceq_inr` assume no pure primitives, the latter with `Side.none`. | [separated](../../../../../Silmaril/SSA/SequentialFoundations/Separation/Thms.lean) needs only a relational interpretation. [not_inl_ceq_pure_inr](../../../../../Silmaril/SSA/ModelPurity/Uniformity/Thms.lean) admits both pure uniformity rules. **False without signature restrictions.** `inconsistent_injections` uses a pure unit-to-zero instruction. `collapse_iter`, `collapse_lab`, `collapse_value` and `collapse_computation` equate any two terms of the same judgment given a zero value.

## Completeness

Claim | Pinned proof or hypothesis | Silmaril comparison
---|---|---
§9.3 | [Syn.category](../../../../../Silmaril/SSA/Krishnaswami/Complete/SynCat/Defs.lean) quotients one-variable pure terms by equality of their subsumptions. Composition is substitution. [Syn.K](../../../../../Silmaril/SSA/Krishnaswami/Complete/TermModel/Thms.lean) quotients impure terms by `Eqv`. [Ops](../../../../../Silmaril/SSA/Krishnaswami/Complete/Ops/Thms.lean) proves the laws for let, contextual case, abort and feedback before descent. | [pure_injective, interpP_iff](../../../../../Silmaril/SSA/SequentialFoundations/Syntax/Thms.lean) give faithfulness in this model and reflection for pure terms.
§9.4 | [Syn.interp](../../../../../Silmaril/SSA/Krishnaswami/Complete/EncDec/Defs.lean) decodes arguments and encodes results. `dec_enc` and `enc_dec` cancel in the quotient. [interp_eq, interpP_eq, den_pack](../../../../../Silmaril/SSA/Krishnaswami/Complete/Complete/Thms.lean) use projections from the iterated product starting at unit. The loop case uses uniformity for the pure state encoder. | `type_eq` proves the object equality omitted in §11.2. `typeIso_eq` identifies the maps with equality transport. `interp_pop`, `interp_eop`, `interp_packed`, `interpP_packed` recover the literal generators and packed terms by heterogeneous equality.

[Completeness](../../../../../Silmaril/SSA/Krishnaswami/Complete/Freyd/Thms.lean) quantifies over universe-zero
models for λ_iter and λ_lab. The native comparison constructs a model
from an action. An inverse for arbitrary choices of premonoidal comparison
maps, linear data, the paper's exact uniformity class and full EEC†
completeness remain separate questions. No essential-image claim is made here.

## Client

Build with `lake build --wfail +Silmaril.SSA.SequentialFoundations.Thms`.
Replay with `lake env leanchecker --fresh Silmaril.SSA.SequentialFoundations.Thms`.

```lean
module
import Silmaril.SSA.SequentialFoundations.Thms

open SSA SSA.SequentialFoundations CategoryTheory
open scoped MonoidalCategory
universe u v w
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [SSA.Distributive V]
local instance : BraidedCategory V := .ofCartesianMonoidalCategory
attribute [local instance] valueSums valueDistributive nativeIteration nativeElgot

noncomputable example (K : IndexedElgotFreyd.{w} V) :
    StrongElgotFreydCategory (includePure K.toElgotFreyd.toFreyd) :=
  nativeStrong K.toElgotFreyd

example (M : ElgotModel V) {Γ A B : V} (g : M.KL.Hom (Γ ⊗ A) (B ⊕ₒ A)) :
    (nativeIteration M.KL.toElgotFreyd).iterate (feedback M.KL g) = M.KL.iter g :=
  iterate_feedback M.KL g
```
