module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Whisker.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Whisker

/-! # Native whiskering in the LetCase syntactic category

On the native LetCase syntactic category (one-variable terms modulo repaired
`AbortEquiv`, #7967), with tensor objects `tensorObj Z X` of type
`product Z X`:

- `whiskerLeftHom Z f : Z ⊗ X ⟶ Z ⊗ Y` and `whiskerRightHom f Z`, from
  `let₂` destructuring, a `let₁` running `f` on one component, and `pair`.
  Both respect `AbortEquiv`.
- `whiskerLeftHom_id`, `whiskerLeftHom_comp`: left whiskering is a functor.
  The proof ports the thesis term-model calculation to native LetCase rules:
  `letBeta`, `pairEta`, `pairBeta`, `bindLet` and `bindLetPair`.
- `whiskerRightHom_id`, `whiskerRightHom_comp`: right whiskering is a functor,
  by the mirrored calculation, with no appeal to a braiding.
- `whiskerLeft_mono`, `whiskerRight_mono`: both are monotone in the repaired
  refinement order for substitution-closed primitive theories. Left
  monotonicity is the whiskering law of `FreydLaws`.

Not proved here, needed for a premonoidal and distributive Freyd structure:
- the unitors and associator with their naturality, pentagon and triangle;
- centrality of the structure maps, and the braiding;
- the distributor;
- the value (pure) category and the Freyd functor.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory
open Silmaril.Isotope.LetCase.LocallyNameless (HasType Tm Refinement AbortEquiv TypedRelation)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

theorem left_congr {Q : TypedRelation Empty Φ τ} (hQ : SubstClosed pe Q) {Z X Y : τ}
    {f f' : Tm Empty Φ 1} (hf : Refinement pe Γ₀ Q (.snoc .nil X) f f' Y) :
    Refinement pe Γ₀ Q (.snoc .nil (product Z X)) (leftTm f) (leftTm f') (product Z Y) :=
  WhiskerProofs.left_congr pe hQ hf

theorem right_congr {Q : TypedRelation Empty Φ τ} (hQ : SubstClosed pe Q) {Z X Y : τ}
    {f f' : Tm Empty Φ 1} (hf : Refinement pe Γ₀ Q (.snoc .nil X) f f' Y) :
    Refinement pe Γ₀ Q (.snoc .nil (product X Z)) (rightTm f) (rightTm f') (product Y Z) :=
  WhiskerProofs.right_congr pe hQ hf

/-- The tensor of objects. -/
@[expose] def tensorObj (X Y : Obj τ Φ pe) : Obj τ Φ pe := ⟨product X.ty Y.ty⟩

/-- Left whiskering `Z ◁ f`. -/
@[expose] def whiskerLeftHom (Z : Obj τ Φ pe) {X Y : Obj τ Φ pe} :
    (X ⟶ Y) → (tensorObj pe Z X ⟶ tensorObj pe Z Y) :=
  Quotient.map (fun a => ⟨leftTm a.1, leftTm_hasType a.2⟩)
    (fun _ _ h => left_congr pe (abortSequence_substClosed pe) h)

/-- Right whiskering `f ▷ Z`. -/
@[expose] def whiskerRightHom {X Y : Obj τ Φ pe} (f : X ⟶ Y) (Z : Obj τ Φ pe) :
    tensorObj pe X Z ⟶ tensorObj pe Y Z :=
  Quotient.map (fun a => ⟨rightTm a.1, rightTm_hasType a.2⟩)
    (fun _ _ h => right_congr pe (abortSequence_substClosed pe) h) f

theorem whiskerLeftHom_id (Z X : Obj τ Φ pe) :
    whiskerLeftHom pe Z (𝟙 X) = 𝟙 (tensorObj pe Z X) :=
  Quotient.sound (Refinement.equiv (WhiskerProofs.left_id pe))

theorem whiskerLeftHom_comp (Z : Obj τ Φ pe) {X Y W : Obj τ Φ pe} (f : X ⟶ Y) (g : Y ⟶ W) :
    whiskerLeftHom pe Z (f ≫ g) = whiskerLeftHom pe Z f ≫ whiskerLeftHom pe Z g :=
  Quotient.inductionOn₂ f g fun a b =>
    (Quotient.sound (Refinement.equiv (WhiskerProofs.left_comp pe a.2 b.2))).symm

theorem whiskerRightHom_comp {X Y W : Obj τ Φ pe} (f : X ⟶ Y) (g : Y ⟶ W) (Z : Obj τ Φ pe) :
    whiskerRightHom pe (f ≫ g) Z = whiskerRightHom pe f Z ≫ whiskerRightHom pe g Z :=
  Quotient.inductionOn₂ f g fun a b =>
    (Quotient.sound (Refinement.equiv (WhiskerProofs.right_comp pe a.2 b.2))).symm

theorem whiskerRightHom_id (X Z : Obj τ Φ pe) :
    whiskerRightHom pe (𝟙 X) Z = 𝟙 (tensorObj pe X Z) :=
  Quotient.sound (Refinement.equiv (WhiskerProofs.right_id pe))

/-- **Left whiskering is monotone** for substitution-closed primitive theories. -/
theorem whiskerLeft_mono {R : TypedRelation Empty Φ τ} (hR : SubstClosed pe R)
    (Z : Obj τ Φ pe) {X Y : Obj τ Φ pe} {f g : X ⟶ Y} (h : (order pe R X Y).le f g) :
    (order pe R (tensorObj pe Z X) (tensorObj pe Z Y)).le (whiskerLeftHom pe Z f)
      (whiskerLeftHom pe Z g) := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  exact left_congr pe (theory_substClosed pe hR) h

/-- Right whiskering is monotone for substitution-closed primitive theories. -/
theorem whiskerRight_mono {R : TypedRelation Empty Φ τ} (hR : SubstClosed pe R)
    {X Y : Obj τ Φ pe} {f g : X ⟶ Y} (Z : Obj τ Φ pe) (h : (order pe R X Y).le f g) :
    (order pe R (tensorObj pe X Z) (tensorObj pe Y Z)).le (whiskerRightHom pe f Z)
      (whiskerRightHom pe g Z) := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  exact right_congr pe (theory_substClosed pe hR) h

end Silmaril.Isotope.LetCase.Syntactic
