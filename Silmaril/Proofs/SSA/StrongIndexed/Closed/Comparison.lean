module

public import Silmaril.SSA.StrongIndexed.Closed.Carriers

public section

namespace Silmaril.SSA.StrongIndexed.Closed.Proofs

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open _root_.SSA (StrongMonad Distributive)

universe u v
variable {V : Type (max u v)} [Category.{v} V] [CartesianMonoidalCategory V]
  [MonoidalClosed V] [HasEqualizers V] {T : StrongMonad V} {Γ : V} {P Q : T.toMonad.Algebra}

theorem action_assoc (P : T.toMonad.Algebra) :
    let a := T.map (unitIso P).hom ≫ P.a ≫ (unitIso P).inv
    T.μ.app _ ≫ a = T.map a ≫ a := by
  dsimp only
  rw [← T.mu_naturality_assoc, P.assoc_assoc, Functor.map_comp_assoc, Functor.map_comp_assoc,
    ← Functor.map_comp_assoc T.toFunctor (unitIso P).inv, Iso.inv_hom_id,
    T.map_id, Category.id_comp]

variable [Distributive V] [HasCoequalizers T.toMonad.Algebra]

theorem evaluate_hom (w : Γ ⟶ hom P Q) :
    evaluate (model T) w ≫ (unitIso Q).hom = Γ ◁ (unitIso P).hom ≫ (decode P Q Γ w).val := by
  change ctxComp (snd _ _) (fst _ _ ≫ w) ≫ (unitIso Q).hom = _
  rw [comp_unitIso, readHom, Equiv.trans_apply, decode_ctxComp, read_comp, decode_comp]
  change lift _ (readHom _ P _) ≫ _ = _
  rw [← comp_unitIso]
  simp only [reidx]
  rw [lift_whiskerRight_assoc, Category.id_comp, ← lift_whiskerLeft, lift_fst_snd, Category.id_comp]

theorem post_hom (f : P ⟶ Q) :
    post (model T) (P := P) (Q := Q) (ordinary (T := T) f) ≫ (unitIso Q).hom = (unitIso P).hom ≫ f.f := by
  change ctxComp (𝟙 _) (toUnit _ ≫ ordinary f) ≫ (unitIso Q).hom = _
  rw [comp_unitIso, readHom, Equiv.trans_apply, decode_ctxComp, read_comp, decode_ordinary]
  change lift _ (unitIso P).hom ≫ snd _ _ ≫ f.f = _
  rw [lift_snd_assoc]

theorem action_linear (w : Γ ⟶ hom P Q) :
    Γ ◁ (T.map (unitIso P).hom ≫ P.a ≫ (unitIso P).inv) ≫ evaluate (model T) w =
      T.str Γ _ ≫ T.map (evaluate (model T) w) ≫ T.map (unitIso Q).hom ≫ Q.a ≫ (unitIso Q).inv := by
  apply (cancel_mono (unitIso Q).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [← Functor.map_comp_assoc, evaluate_hom, ← whiskerLeft_comp_assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    whiskerLeft_comp_assoc, (decode P Q Γ w).property, extend,
    T.whiskerLeft_map_str_assoc, Functor.map_comp_assoc T.toFunctor (Γ ◁ (unitIso P).hom)]
  rfl

theorem free_of_iso (H : Actions (model T) T) (i : ∀ P : T.toMonad.Algebra, H.alg P ≅ P)
    (h : ∀ P, (i P).hom.f = (unitIso P).hom) : HasFree H := by
  constructor
  · intro A Q f
    let P : T.toMonad.Algebra := freeObj (model T) A
    let g : P ⟶ (show T.toMonad.Algebra from Q) := (i P).inv ≫ f ≫ (i Q).hom
    refine ⟨ordinary (T := T) g, (cancel_mono (unitIso Q).hom).mp ?_⟩
    erw [post_hom, ← h, ← h]
    exact congrArg Monad.Algebra.Hom.f ((i P).hom_inv_id_assoc (f ≫ (i Q).hom))
  · exact fun A => ⟨_, ⟨i (T.toMonad.free.obj A)⟩⟩

end Silmaril.SSA.StrongIndexed.Closed.Proofs
