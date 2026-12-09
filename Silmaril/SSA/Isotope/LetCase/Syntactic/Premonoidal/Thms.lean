module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Associator.Thms
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Initial.Thms
public import Silmaril.SSA.Isotope.LetCase.Categorical.Ordered.Defs
public import Silmaril.Semantics.Categories.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Premonoidal

/-! # The native LetCase syntactic category is premonoidal

On the native LetCase syntactic category (one-variable terms modulo repaired
`AbortEquiv`), LetCase syntax only:

- `isCentral_of_pure`: the class of a pure one-variable term is central. Both
  schedules normalize to the same term by pushing past the paired
  destructuring (`bindLet`, `bindLetPair`, `pairBeta`) and substituting the
  pure term (`letBeta`). Two arbitrary effects are never exchanged.
- `associator_central`, `leftUnitor_central`, `rightUnitor_central`: the
  structure maps are pure structural terms, so they are central.
- `premonoidalCategory`: a checked `PremonoidalCategory` instance. The tensor
  of arrows is defined as `f ▷ _ ≫ _ ◁ g`. Every other field is a theorem
  proved natively in `Whisker`, `Unitors`, `Associator` or here.
- `freydLaws`: for a substitution-closed primitive theory `R`, the refinement
  preorder `order pe R` makes composition, left whiskering and the chosen
  copairing monotone. This is `LetCase`'s `FreydLaws` interface, with no
  iteration.

The braiding is in `LetCase.Syntactic.Braiding` and the left distributor in
`LetCase.Syntactic.Distributor`. Not covered here: the value category and the
Freyd functor, and the interpretation and reflection of LetCase derivations.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory CategoryTheory.PremonoidalCategory
open scoped MonoidalCategory PremonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless (HasType Pure Refinement Tm TypedRelation)
open Silmaril.Isotope.LetCase.Semantics.Categorical.Ordered (FreydLaws)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- The tensor data: native whiskerings, unit, associator and unitors. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (Obj τ Φ pe) where
  tensorObj := tensorObj pe
  whiskerLeft := whiskerLeftHom pe
  whiskerRight := whiskerRightHom pe
  tensorHom f g := whiskerRightHom pe f _ ≫ whiskerLeftHom pe _ g
  tensorUnit := unitObj pe
  associator := associator pe
  leftUnitor := leftUnitor pe
  rightUnitor := rightUnitor pe

/-- **Pure terms are central.** -/
theorem isCentral_of_pure {X Y : Obj τ Φ pe} {t : Tm Empty Φ 1}
    (ht : HasType Φ Γ₀ (.snoc .nil X.ty) t Y.ty) (hp : Pure pe t) :
    @IsCentral (Obj τ Φ pe) _ _ X Y (Quotient.mk _ ⟨t, ht⟩) :=
  ⟨fun g => Quotient.inductionOn g fun b =>
      Quotient.sound (Refinement.equiv (PremonoidalProofs.pure_left_central pe ht hp b.2)),
    fun g => Quotient.inductionOn g fun b =>
      Quotient.sound (Refinement.equiv (PremonoidalProofs.pure_right_central pe ht hp b.2))⟩

theorem associator_central (X Y Z : Obj τ Φ pe) : IsCentral (associator pe X Y Z).hom :=
  isCentral_of_pure pe assocTm_hasType (.let₂ .bv (.let₂ .bv (.pair .bv (.pair .bv .bv))))

theorem leftUnitor_central (X : Obj τ Φ pe) : IsCentral (leftUnitor pe X).hom :=
  isCentral_of_pure pe unitLInv_hasType (.let₂ .bv .bv)

theorem rightUnitor_central (X : Obj τ Φ pe) : IsCentral (rightUnitor pe X).hom :=
  isCentral_of_pure pe unitRInv_hasType (.let₂ .bv .bv)

/-- **The native LetCase syntactic category is premonoidal.** -/
instance premonoidalCategory : PremonoidalCategory (Obj τ Φ pe) where
  tensorHom_def _ _ := rfl
  whiskerLeft_id := whiskerLeftHom_id pe
  whiskerLeft_comp := whiskerLeftHom_comp pe
  id_whiskerRight := whiskerRightHom_id pe
  comp_whiskerRight := whiskerRightHom_comp pe
  associator_central := associator_central pe
  leftUnitor_central := leftUnitor_central pe
  rightUnitor_central := rightUnitor_central pe
  associator_naturality_left := associator_naturality_left pe
  associator_naturality_middle := associator_naturality_middle pe
  associator_naturality_right := associator_naturality_right pe
  leftUnitor_naturality := leftUnitor_naturality pe
  rightUnitor_naturality := rightUnitor_naturality pe
  pentagon := pentagon pe
  triangle := triangle pe

/-- **The order laws.** For a substitution-closed primitive theory, the
refinement preorder makes composition, left whiskering and the chosen copairing
monotone. -/
theorem freydLaws {R : TypedRelation Empty Φ τ} (hR : SubstClosed pe R) :
    @FreydLaws (Obj τ Φ pe) _ _ _ (fun X Y => order pe R X Y) :=
  @FreydLaws.mk (Obj τ Φ pe) _ _ _ (fun X Y => order pe R X Y)
    (comp_mono pe hR) (fun X _ _ _ _ => whiskerLeft_mono pe hR X) (coprod_desc_mono pe hR)

end Silmaril.Isotope.LetCase.Syntactic
