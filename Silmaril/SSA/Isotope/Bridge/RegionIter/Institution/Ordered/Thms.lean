module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Ordered.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Institution.Ordered

/-! # The ordered refinement institutions and the compiler comorphism

Over the primitive signature category `InstrSig τ ε`, for a fixed strong Elgot
Freyd functor `J` (as in #7810):

- `orderedRegionInst J`: native λSSA region inequalities (full syntax,
  nested CFGs included) in ordered coherent region models. Each model
  carries its chosen hom preorder and the `Ordered.Laws` for it.
- `orderedIterInst J`: compiled LetIter inequalities in ordered
  LetIter-coherent models.
- Reducts restrict the instruction interpretation along a signature map
  and keep the chosen order and its laws unchanged (`reduct_order`). The
  order lives on the computation category, which a signature map does not
  touch. The satisfaction conditions are `regionLe_map_iff` (from the
  existing `denoteRegion_reduct`) and `iterLe_map_iff` (from `denote_relabel`
  and LetIter coherence).
- `orderedEncodeComorphism J central`: an institution comorphism over the
  identity on signatures. Sentences translate by `encodeEquation`
  (`SSAIter.encodeRegion` on both sides), and models forget LetIter coherence.
  Its satisfaction condition `encodeLe_iff` is #7827's `denoteRegion_le_iff`,
  model by model, for the model's own order.

Not claimed: completeness of syntactic refinement for these models, or any
relation to the undefined-behaviour ordered-algebra or observational
institutions.
-/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Institution (Inst Room)

variable {τ ε : Type} [TypeFormers τ] {P Q S : InstrSig τ ε}

section Rooms

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

/-- Restrict an ordered region model along a signature map, keeping its order. -/
@[expose] def OrderedRegionModel.reduct (g : P ⟶ Q) (K : OrderedRegionModel J Q) : OrderedRegionModel J P :=
  ⟨K.model.reduct g, K.order⟩

/-- Restrict an ordered LetIter-coherent model along a signature map, keeping its order. -/
@[expose] noncomputable def OrderedIterModel.reduct (g : P ⟶ Q) (K : OrderedIterModel J Q) :
    OrderedIterModel J P :=
  ⟨IterModel.reduct g K.model, K.order⟩

/-- Reducts carry the chosen order and its laws unchanged. -/
theorem OrderedRegionModel.reduct_order (g : P ⟶ Q) (K : OrderedRegionModel J Q) :
    (K.reduct g).order = K.order := rfl

/-- Reducts carry the chosen order and its laws unchanged. -/
theorem OrderedIterModel.reduct_order (g : P ⟶ Q) (K : OrderedIterModel J Q) :
    (K.reduct g).order = K.order := rfl

theorem OrderedRegionModel.reduct_id (K : OrderedRegionModel J P) : K.reduct (𝟙 P) = K := by
  cases K; simp [OrderedRegionModel.reduct]

theorem OrderedRegionModel.reduct_comp (f : P ⟶ Q) (g : Q ⟶ S) (K : OrderedRegionModel J S) :
    K.reduct (f ≫ g) = (K.reduct g).reduct f := by
  cases K; simp [OrderedRegionModel.reduct]

theorem OrderedIterModel.reduct_id (K : OrderedIterModel J P) : K.reduct (𝟙 P) = K := by
  cases K; simp [OrderedIterModel.reduct, IterModel.reduct_id]

theorem OrderedIterModel.reduct_comp (f : P ⟶ Q) (g : Q ⟶ S) (K : OrderedIterModel J S) :
    K.reduct (f ≫ g) = (K.reduct g).reduct f := by
  cases K; simp [OrderedIterModel.reduct, IterModel.reduct_comp]

/-- Satisfaction condition for native region inequalities. -/
theorem regionLe_map_iff (g : P ⟶ Q) (K : OrderedRegionModel J Q) (e : RegionInequality P) :
    RegionLe J K (mapRegionEquation g e) ↔ RegionLe J (K.reduct g) e :=
  OrderedProofs.regionLe_map_iff g K e

/-- Satisfaction condition for compiled LetIter inequalities. -/
theorem iterLe_map_iff (g : P ⟶ Q) (K : OrderedIterModel J Q) (e : IterInequality P) :
    IterLe J K (mapIterEquation g e) ↔ IterLe J (K.reduct g) e :=
  OrderedProofs.iterLe_map_iff g K e

/-- Model reduct between ordered region models. -/
@[expose] noncomputable def regionReductFunctor (g : P ⟶ Q) :
    (orderedRegionRoom J Q).Mod ⥤ (orderedRegionRoom J P).Mod :=
  ShrinkHoms.inverse.{0} (Discrete (OrderedRegionModel J Q)) ⋙
    Discrete.functor (fun K => Discrete.mk (K.reduct g)) ⋙
    ShrinkHoms.functor.{0} (Discrete (OrderedRegionModel J P))

/-- Model reduct between ordered LetIter-coherent models. -/
@[expose] noncomputable def iterReductFunctor (g : P ⟶ Q) :
    (orderedIterRoom J Q).Mod ⥤ (orderedIterRoom J P).Mod :=
  ShrinkHoms.inverse.{0} (Discrete (OrderedIterModel J Q)) ⋙
    Discrete.functor (fun K => Discrete.mk (K.reduct g)) ⋙
    ShrinkHoms.functor.{0} (Discrete (OrderedIterModel J P))

/-- Relabelling native region inequalities. -/
@[expose] noncomputable def regionCorridor (g : P ⟶ Q) : orderedRegionRoom J P ⟶ orderedRegionRoom J Q where
  sen := mapRegionEquation g
  mod := regionReductFunctor g
  sat K e := regionLe_map_iff g (ShrinkHoms.fromShrinkHoms K).as e

/-- Relabelling compiled LetIter inequalities. -/
@[expose] noncomputable def iterCorridor (g : P ⟶ Q) : orderedIterRoom J P ⟶ orderedIterRoom J Q where
  sen := mapIterEquation g
  mod := iterReductFunctor g
  sat K e := iterLe_map_iff g (ShrinkHoms.fromShrinkHoms K).as e

theorem regionCorridor_id (P : InstrSig τ ε) : regionCorridor (J := J) (𝟙 P) = 𝟙 (orderedRegionRoom J P) :=
  Room.hom_ext (funext OrderedProofs.mapRegionEquation_id)
    (OrderedProofs.functor_ext_from_discrete fun K =>
      congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk) (OrderedRegionModel.reduct_id K.fromShrinkHoms.as))

theorem regionCorridor_comp (f : P ⟶ Q) (g : Q ⟶ S) :
    regionCorridor (J := J) (f ≫ g) = regionCorridor f ≫ regionCorridor g :=
  Room.hom_ext (funext (OrderedProofs.mapRegionEquation_comp f g))
    (OrderedProofs.functor_ext_from_discrete fun K =>
      congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk) (OrderedRegionModel.reduct_comp f g K.fromShrinkHoms.as))

theorem iterCorridor_id (P : InstrSig τ ε) : iterCorridor (J := J) (𝟙 P) = 𝟙 (orderedIterRoom J P) :=
  Room.hom_ext (funext OrderedProofs.mapIterEquation_id)
    (OrderedProofs.functor_ext_from_discrete fun K =>
      congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk) (OrderedIterModel.reduct_id K.fromShrinkHoms.as))

theorem iterCorridor_comp (f : P ⟶ Q) (g : Q ⟶ S) :
    iterCorridor (J := J) (f ≫ g) = iterCorridor f ≫ iterCorridor g :=
  Room.hom_ext (funext (OrderedProofs.mapIterEquation_comp f g))
    (OrderedProofs.functor_ext_from_discrete fun K =>
      congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk) (OrderedIterModel.reduct_comp f g K.fromShrinkHoms.as))

/-- Native region inequalities over primitive signatures. -/
@[expose] noncomputable def orderedRegionInst (J : V ⥤ C) [StrongElgotFreydCategory J] :
    InstrSig τ ε ⥤ Room.{0, 0, 1} where
  obj := orderedRegionRoom J
  map g := regionCorridor g
  map_id := regionCorridor_id
  map_comp := regionCorridor_comp

/-- Compiled LetIter inequalities over primitive signatures. -/
@[expose] noncomputable def orderedIterInst (J : V ⥤ C) [StrongElgotFreydCategory J] :
    InstrSig τ ε ⥤ Room.{0, 0, 1} where
  obj := orderedIterRoom J
  map g := iterCorridor g
  map_id := iterCorridor_id
  map_comp := iterCorridor_comp

/-- Forget LetIter coherence, keeping the order. -/
@[expose] noncomputable def forgetFunctor (P : InstrSig τ ε) :
    (orderedIterRoom J P).Mod ⥤ (orderedRegionRoom J P).Mod :=
  ShrinkHoms.inverse.{0} (Discrete (OrderedIterModel J P)) ⋙
    Discrete.functor (fun K => Discrete.mk (⟨K.model.val, K.order⟩ : OrderedRegionModel J P)) ⋙
    ShrinkHoms.functor.{0} (Discrete (OrderedRegionModel J P))

variable [FreydCategory.CentralUnit J]
  (central : ∀ X : V, PremonoidalCategory.IsCentral
    (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
      (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv))

include central in
/-- **A compiled inequality holds exactly when the native one does**, in the
model's own order (#7827). -/
theorem encodeLe_iff (K : OrderedIterModel J P) (e : RegionInequality P) :
    IterLe J K (encodeEquation e) ↔ RegionLe J ⟨K.model.val, K.order⟩ e :=
  OrderedProofs.encodeLe_iff central K e

/-- Compile native region inequalities, forgetting LetIter coherence of models. -/
@[expose] noncomputable def encodeCorridor (P : InstrSig τ ε) : orderedRegionRoom J P ⟶ orderedIterRoom J P where
  sen := encodeEquation
  mod := forgetFunctor P
  sat K e := encodeLe_iff central (ShrinkHoms.fromShrinkHoms K).as e

include central in
theorem encodeCorridor_natural (g : P ⟶ Q) :
    regionCorridor g ≫ encodeCorridor central Q = encodeCorridor central P ≫ iterCorridor g :=
  Room.hom_ext (funext (encodeEquation_map g))
    (OrderedProofs.functor_ext_from_discrete fun _ => by rfl)

/-- The bundled native region refinement institution. -/
@[expose] noncomputable def orderedRegionInstitution (J : V ⥤ C) [StrongElgotFreydCategory J] (τ ε : Type)
    [TypeFormers τ] : Inst.{1, 0, 0, 0, 1} :=
  ⟨InstrSig τ ε, orderedRegionInst J⟩

/-- The bundled compiled LetIter refinement institution. -/
@[expose] noncomputable def orderedIterInstitution (J : V ⥤ C) [StrongElgotFreydCategory J] (τ ε : Type)
    [TypeFormers τ] : Inst.{1, 0, 0, 0, 1} :=
  ⟨InstrSig τ ε, orderedIterInst J⟩

/-- **The native region compiler as a comorphism of refinement institutions.** -/
@[expose] noncomputable def orderedEncodeComorphism (τ ε : Type) [TypeFormers τ] :
    Inst.CoHom (orderedRegionInstitution J τ ε) (orderedIterInstitution J τ ε) where
  Φ := 𝟭 (InstrSig τ ε)
  ρ := { app := encodeCorridor central, naturality := fun {_ _} g => encodeCorridor_natural central g }

end Rooms

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
