module

public import Silmaril.SSA.TermModelImage.Defs
import Silmaril.SSA.CalculusInstitution.KleisliImageSurjectivity
import Silmaril.Proofs.SSA.TermModelImage.Cardinality

/-!
# Does the term model come from a monad?

Neel Krishnaswami, *ssa-v2*, `notes/proofs.md` §9.5.
These new Silmaril results separate two signatures at the original
syntactic base. See `NOTICES/KrishnaswamiSSA` and
`docs/projects/compilers/ssa-v2/sequential-acceptance.md`.
-/

public section

namespace SSA.TermModelImage

open CategoryTheory MonoidalCategory
open Silmaril.SSA.CalculusInstitution.Freyd.KleisliImage

/-- For every result A, some pure type represents computations returning A
naturally in the input. No new type constructor is required. -/
theorem inImage_iff_representable (S : Sig) :
    InImage S ↔ Representable (Syn.K S).toIndexedFreyd :=
  essImage_iff (model S)

/-- An indexed Freyd equivalence to a Kleisli model suffices provided it
intertwines iteration on open bodies. It transports the primitive assignments. -/
theorem inImage_iff_realization (S : Sig) :
    InImage S ↔ ∃ (T : StrongElgotMonad (Syn S))
      (e : (Syn.K S).toIndexedFreyd.Equiv T.toIndexedElgotFreyd.toIndexedFreyd),
      ∀ {Δ A B : Syn S} (g : (Syn.K S).Hom (Δ ⊗ A) (B ⊕ₒ A)),
        e.fwd ((Syn.K S).iter g) = T.toIndexedElgotFreyd.iter (e.fwd g) :=
  (inImage_iff_representable S).trans (elgot_iff (Syn.K S)).symm

/-- A pure map from unit to zero collapses the term model. -/
theorem inImage_of_unit_to_zero {S : Sig} (z : Tm S .pure [.unit] .zero) : InImage S :=
  (essSurj_of_unit_to_zero (Syn S) S (Syn.mk z)).mem_essImage (model S)

/-- With just one pure unit-to-zero instruction the term model is in the image. -/
theorem inconsistent_inImage : InImage SequentialFoundations.inconsistent :=
  inImage_of_unit_to_zero (.pop () .unit)

/-- In the absence of pure primitives, every result type has only finitely
many pure maps from unit, even if the signature has base sorts. -/
theorem finite_unit_hom {S : Sig} [IsEmpty S.POp] (A : Syn S) : Finite (𝟙_ (Syn S) ⟶ A) :=
  Proofs.finite_unit_hom A

/-- Computation equality retains the number of requests. -/
theorem ticks_injective : Function.Injective ticks :=
  Proofs.ticks_injective

/-- Even at unit input, no pure type can encode all computations returning unit.
This rules out the hom-set formula for any putative monad on the same base. -/
theorem tick_no_encoding (A : Syn tickSig)
    (encode : (Syn.K tickSig).Hom (𝟙_ (Syn tickSig)) (𝟙_ (Syn tickSig)) → (𝟙_ (Syn tickSig) ⟶ A)) :
    ¬ Function.Injective encode :=
  Proofs.tick_no_encoding A encode

/-- Already the presheaf for the unit result has no representing object. -/
theorem tick_unrepresented :
    ¬ (computations (Syn.K tickSig).toIndexedFreyd (𝟙_ (Syn tickSig))).IsRepresentable :=
  Proofs.tick_unrepresented

/-- With just one effectful unit-to-unit instruction the term model is outside the image. -/
theorem tick_not_inImage : ¬ InImage tickSig :=
  fun h => tick_unrepresented ((inImage_iff_representable tickSig).mp h (𝟙_ (Syn tickSig)))

/-- The negative example separates the two closed injections of unit. -/
theorem tick_distinct_tags :
    ¬ Eqv (Tm.inl .unit : Tm tickSig .imp [] (.sum .unit .unit)) (Tm.inr .unit) :=
  TypeModel.not_inl_eqv_inr tickSig

end SSA.TermModelImage
