module

public import Silmaril.Logic.Hoare.Transport.Resources
import Silmaril.Proofs.Logic.Hoare.Transport.Resources

/-! # Exact inverse image of separation assertions -/

public section

namespace Silmaril.Logic.Hoare.Transport

open Separation

variable {S T U : Resource} {p : T.carrier → S.carrier} {q : U.carrier → T.carrier}

/-- Singleton predicates detect both preservation of joins and lifting
of every split of a given whole. No cancellation is required. -/
theorem preservesSep_iff : PreservesSep S T p ↔ MapsJoin S T p ∧ LiftsSplit S T p :=
  Proofs.sep_iff

/-- Wand instead requires lifting every extension of a given part. -/
theorem preservesWand_iff : PreservesWand S T p ↔ MapsJoin S T p ∧ LiftsExtension S T p :=
  Proofs.wand_iff

theorem PreservesSep.comp (f : PreservesSep S T p) (g : PreservesSep T U q) :
    PreservesSep S U (p ∘ q) :=
  fun P F => (congrArg (Set.preimage q) (f P F)).trans (g _ _)

theorem PreservesWand.comp (f : PreservesWand S T p) (g : PreservesWand T U q) :
    PreservesWand S U (p ∘ q) :=
  fun P Q => (congrArg (Set.preimage q) (f P Q)).trans (g _ _)

/-- Transport a *framed* contract through a semantics-preserving translation.
Fix the code and the mode of the two judgments, and write each postcondition
as a family indexed by return values. This works even when weakening requires
side conditions. It does not infer locality or a frame rule from join laws. -/
theorem PreservesSep.framed (h : PreservesSep S T p) {X Y : Type*} (ret : Y → X)
    {J : Set S.carrier → (X → Set S.carrier) → Prop}
    {K : Set T.carrier → (Y → Set T.carrier) → Prop}
    (transport : ∀ P Q, J P Q → K (p ⁻¹' P) (fun y => p ⁻¹' Q (ret y)))
    {P F : Set S.carrier} {Q : X → Set S.carrier}
    (valid : J (S.sep P F) (fun x => S.sep (Q x) F)) :
    K (T.sep (p ⁻¹' P) (p ⁻¹' F))
      (fun y => T.sep (p ⁻¹' Q (ret y)) (p ⁻¹' F)) := by
  have ht := transport _ _ valid
  simpa only [show ∀ a b, p ⁻¹' S.sep a b = T.sep (p ⁻¹' a) (p ⁻¹' b) from h] using ht

/-- Reuse the forward join law of an existing separation model morphism. -/
theorem hom_preservesSep_iff {A : Signature} {M N : Model A} (f : Model.Hom N M) :
    PreservesSep M.resource N.resource f.map ↔ LiftsSplit M.resource N.resource f.map :=
  preservesSep_iff.trans (and_iff_right (show MapsJoin _ _ _ from f.join))

/-- Transport arbitrary base separation formulas, including negation.
Atoms and the unit require exact preimages. -/
theorem assertion_preimage {A B : Signature} (M : Model A) (N : Model B)
    (f : A.Atom → B.Atom) (p : N.resource.carrier → M.resource.carrier)
    (hatom : ∀ a, p ⁻¹' M.atom a = N.atom (f a))
    (hemp : p ⁻¹' {M.resource.unit} = {N.resource.unit})
    (hsep : PreservesSep M.resource N.resource p)
    (hwand : PreservesWand M.resource N.resource p) (a : Assertion A) :
    p ⁻¹' a.denote M = (a.map f).denote N :=
  Proofs.assertion_preimage M N f p hatom hemp hsep hwand a

end Silmaril.Logic.Hoare.Transport
