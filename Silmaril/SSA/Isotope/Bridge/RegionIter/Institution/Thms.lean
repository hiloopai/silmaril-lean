module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Institution.Functor.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.RegionIter.Institution

/-! # Native region equations, compiled LetIter equations, and the compiler comorphism

Over the existing primitive signature category `InstrSig τ ε`:

- `regionInst J`: full native λSSA region equations (`RegionEquation`), with
  the existing discrete categories of coherent region models and the existing
  model reduct `reductFunctor`. A model satisfies an equation when the chosen
  `denoteRegion` arrows agree. Sentence translation relabels instructions
  (`Region.mapInstr`), and the satisfaction condition is the existing
  `CoherentRegionModel.denoteRegion_reduct`. This extends `ssaInst`
  (structured single-exit `Code`) to nested CFGs and arbitrary exit families.
- `iterInst J`: equations between exactly typed LetIter terms, in coherent
  region models whose LetIter denotation is typing-coherent (`IterModel`).
  The satisfaction condition rests on `denote_relabel`: a relabelled
  derivation denotes, under the original interpretation, what the original
  derivation denotes under the restricted one.
- `encodeComorphism J central`: an institution comorphism over the identity on
  signatures. It translates sentences by `SSAIter.encodeRegion` on both sides
  (`encodeEquation`) and models by forgetting LetIter coherence.
  - Satisfaction (`encodeSat_iff`): in every LetIter-coherent model, a native
    region equation holds exactly when its compiled equation holds. This is
    #7745's `denoteRegion_encodeRegion` with `transport_cancel_sum`, model by
    model. `central` assumes the transported diagonals of `J` are central at
    every object; a shared tensor comparison gives this.
  - Naturality (`encodeCorridor_natural`) rests on the syntactic lemma that
    compilation commutes with instruction relabelling, scoping included
    (`encodeRegion_mapInstr`).

Not claimed: anything about observation reflection or refinement. The model
class is the fixed-`J` coherent class, not the repaired class over all `J`.
-/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Institution (Inst Room)
open LambdaSSA.Semantics.Categorical (denoteRegion)
open LetIter.Semantics.Categorical (denote)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

variable {τ ε : Type} [TypeFormers τ] {P Q S : InstrSig τ ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

/-- Compilation commutes with instruction relabelling. -/
theorem encodeRegion_mapInstr {Φ Ψ : Type} (f : Φ → Ψ) {r : LambdaSSA.Region Φ} {labels n : Nat}
    (hs : r.Scoped labels n) (hs' : (r.mapInstr f).Scoped labels n) :
    (Morphism.SSAIter.encodeRegion r hs).mapInstr f = Morphism.SSAIter.encodeRegion (r.mapInstr f) hs' :=
  NativeProofs.encodeRegion_mapInstr f hs hs'

theorem encodeEquation_map (g : P ⟶ Q) (e : RegionEquation P) :
    encodeEquation (mapRegionEquation g e) = mapIterEquation g (encodeEquation e) :=
  NativeProofs.encodeEquation_map g e

section Rooms

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

omit [FreydCategory.CentralUnit J] in
/-- Relabelled LetIter derivations denote what the originals denote in the
restricted interpretation. -/
theorem denote_relabel {M : LetIter.Semantics.Categorical.TypeModel τ V} (g : P ⟶ Q)
    (I : LetIter.Semantics.Categorical.InstructionModel J M Q.Instr) {Γ : Ctx Empty τ} {n : Nat}
    {β : BoundCtx τ n} {a : ITm Empty P.Instr n} {A : τ} (d : IDer P.Instr Γ β a A) :
    (letI := I; denote J M (relabel g d)) = (letI := restrictInstructions g I; denote J M d) :=
  NativeProofs.denote_relabel g I d

omit [FreydCategory.CentralUnit J] in
theorem regionSat_map_iff (g : P ⟶ Q) (K : CoherentRegionModel J Q) (e : RegionEquation P) :
    (letI := K.instructions; denoteRegion J K.types (mapRegionSide g e.2.1).2) =
        (letI := K.instructions; denoteRegion J K.types (mapRegionSide g e.2.2).2) ↔
      (letI := (K.reduct g).instructions; denoteRegion J (K.reduct g).types e.2.1.2) =
        (letI := (K.reduct g).instructions; denoteRegion J (K.reduct g).types e.2.2.2) :=
  NativeProofs.regionSat_map_iff g K e

omit [FreydCategory.CentralUnit J] in
/-- Restricting a LetIter-coherent model keeps LetIter coherence. -/
theorem iter_reduct_coherent (g : P ⟶ Q) (K : IterModel J Q) :
    letI := (K.val.reduct g).instructions
    LetIter.Semantics.Categorical.TypingCoherent (ν := Empty) J (K.val.reduct g).types P.Instr :=
  NativeProofs.iter_reduct_coherent g K

/-- The reduct of a LetIter-coherent model. -/
@[expose] noncomputable def IterModel.reduct (g : P ⟶ Q) (K : IterModel J Q) : IterModel J P :=
  ⟨K.val.reduct g, iter_reduct_coherent g K⟩

omit [FreydCategory.CentralUnit J] in
theorem IterModel.reduct_id (K : IterModel J P) : IterModel.reduct (𝟙 P) K = K :=
  Subtype.ext (CoherentRegionModel.reduct_id K.val)

omit [FreydCategory.CentralUnit J] in
theorem IterModel.reduct_comp (f : P ⟶ Q) (g : Q ⟶ S) (K : IterModel J S) :
    IterModel.reduct (f ≫ g) K = IterModel.reduct f (IterModel.reduct g K) :=
  Subtype.ext (CoherentRegionModel.reduct_comp f g K.val)

omit [FreydCategory.CentralUnit J] in
theorem iterSat_map_iff (g : P ⟶ Q) (K : IterModel J Q) (e : IterEquation P) :
    (∀ (da : IDer Q.Instr Γ₀ e.1.bound (mapIterSide g e.2.1).1 e.1.result)
        (db : IDer Q.Instr Γ₀ e.1.bound (mapIterSide g e.2.2).1 e.1.result),
        (letI := K.val.instructions; denote J K.val.types da) = (letI := K.val.instructions; denote J K.val.types db)) ↔
      (∀ (da : IDer P.Instr Γ₀ e.1.bound e.2.1.1 e.1.result) (db : IDer P.Instr Γ₀ e.1.bound e.2.2.1 e.1.result),
        (letI := (IterModel.reduct g K).val.instructions; denote J (IterModel.reduct g K).val.types da) =
          (letI := (IterModel.reduct g K).val.instructions; denote J (IterModel.reduct g K).val.types db)) :=
  NativeProofs.iterSat_map_iff g K e

/-- Relabelling native region equations, along the existing model reduct. -/
@[expose] noncomputable def regionCorridor (g : P ⟶ Q) : regionRoom J P ⟶ regionRoom J Q where
  sen := mapRegionEquation g
  mod := reductFunctor g
  sat K e := regionSat_map_iff g (ShrinkHoms.fromShrinkHoms K).as e

theorem regionCorridor_id (P : InstrSig τ ε) : regionCorridor (J := J) (𝟙 P) = 𝟙 (regionRoom J P) := by
  refine Room.hom_ext (funext NativeProofs.mapRegionEquation_id) ?_
  refine NativeProofs.functor_ext_from_discrete fun K => ?_
  exact congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk) (CoherentRegionModel.reduct_id K.fromShrinkHoms.as)

theorem regionCorridor_comp (f : P ⟶ Q) (g : Q ⟶ S) :
    regionCorridor (J := J) (f ≫ g) = regionCorridor f ≫ regionCorridor g := by
  refine Room.hom_ext (funext (NativeProofs.mapRegionEquation_comp f g)) ?_
  refine NativeProofs.functor_ext_from_discrete fun K => ?_
  exact congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk)
    (CoherentRegionModel.reduct_comp f g K.fromShrinkHoms.as)

/-- Full native region equations over primitive signatures. -/
@[expose] noncomputable def regionInst (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J] : InstrSig τ ε ⥤ Room.{0, 0, 1} where
  obj := regionRoom J
  map g := regionCorridor g
  map_id := regionCorridor_id
  map_comp := regionCorridor_comp

/-- Model reduct between LetIter-coherent models. -/
@[expose] noncomputable def iterReductFunctor (g : P ⟶ Q) : (iterRoom J Q).Mod ⥤ (iterRoom J P).Mod :=
  ShrinkHoms.inverse.{0} (Discrete (IterModel J Q)) ⋙
    Discrete.functor (fun K => Discrete.mk (IterModel.reduct g K)) ⋙
    ShrinkHoms.functor.{0} (Discrete (IterModel J P))

/-- Relabelling compiled LetIter equations. -/
@[expose] noncomputable def iterCorridor (g : P ⟶ Q) : iterRoom J P ⟶ iterRoom J Q where
  sen := mapIterEquation g
  mod := iterReductFunctor g
  sat K e := iterSat_map_iff g (ShrinkHoms.fromShrinkHoms K).as e

omit [FreydCategory.CentralUnit J] in
theorem iterCorridor_id (P : InstrSig τ ε) : iterCorridor (J := J) (𝟙 P) = 𝟙 (iterRoom J P) := by
  refine Room.hom_ext (funext NativeProofs.mapIterEquation_id) ?_
  refine NativeProofs.functor_ext_from_discrete fun K => ?_
  exact congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk) (IterModel.reduct_id K.fromShrinkHoms.as)

omit [FreydCategory.CentralUnit J] in
theorem iterCorridor_comp (f : P ⟶ Q) (g : Q ⟶ S) :
    iterCorridor (J := J) (f ≫ g) = iterCorridor f ≫ iterCorridor g := by
  refine Room.hom_ext (funext (NativeProofs.mapIterEquation_comp f g)) ?_
  refine NativeProofs.functor_ext_from_discrete fun K => ?_
  exact congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk)
    (IterModel.reduct_comp f g K.fromShrinkHoms.as)

/-- Compiled LetIter equations over primitive signatures. -/
@[expose] noncomputable def iterInst (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J] : InstrSig τ ε ⥤ Room.{0, 0, 1} where
  obj := iterRoom J
  map g := iterCorridor g
  map_id := iterCorridor_id
  map_comp := iterCorridor_comp

/-- Forget LetIter coherence. -/
@[expose] noncomputable def forgetFunctor (P : InstrSig τ ε) : (iterRoom J P).Mod ⥤ (regionRoom J P).Mod :=
  ShrinkHoms.inverse.{0} (Discrete (IterModel J P)) ⋙
    Discrete.functor (fun K => Discrete.mk K.val) ⋙
    ShrinkHoms.functor.{0} (Discrete (CoherentRegionModel J P))

variable (central : ∀ X : V, PremonoidalCategory.IsCentral
    (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
      (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv))

include central in
/-- **The compiled equation holds exactly when the native one does.** -/
theorem encodeSat_iff (K : IterModel J P) (e : RegionEquation P) :
    (∀ (da : IDer P.Instr Γ₀ (encodeEquation e).1.bound (encodeEquation e).2.1.1 (encodeEquation e).1.result)
        (db : IDer P.Instr Γ₀ (encodeEquation e).1.bound (encodeEquation e).2.2.1 (encodeEquation e).1.result),
        (letI := K.val.instructions; denote J K.val.types da) = (letI := K.val.instructions; denote J K.val.types db)) ↔
      (letI := K.val.instructions; denoteRegion J K.val.types e.2.1.2) =
        (letI := K.val.instructions; denoteRegion J K.val.types e.2.2.2) :=
  NativeProofs.encodeSat_iff central K e

/-- Compile native region equations, forgetting LetIter coherence of models. -/
@[expose] noncomputable def encodeCorridor (P : InstrSig τ ε) : regionRoom J P ⟶ iterRoom J P where
  sen := encodeEquation
  mod := forgetFunctor P
  sat K e := encodeSat_iff central (ShrinkHoms.fromShrinkHoms K).as e

include central in
theorem encodeCorridor_natural (g : P ⟶ Q) :
    regionCorridor g ≫ encodeCorridor central Q = encodeCorridor central P ≫ iterCorridor g :=
  Room.hom_ext (funext (encodeEquation_map g))
    (NativeProofs.functor_ext_from_discrete fun _ => by rfl)

/-- The bundled native region institution. -/
@[expose] noncomputable def regionInstitution (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J] (τ ε : Type) [TypeFormers τ] :
    Inst.{1, 0, 0, 0, 1} :=
  ⟨InstrSig τ ε, regionInst J⟩

/-- The bundled compiled LetIter institution. -/
@[expose] noncomputable def iterInstitution (J : V ⥤ C) [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J] (τ ε : Type) [TypeFormers τ] :
    Inst.{1, 0, 0, 0, 1} :=
  ⟨InstrSig τ ε, iterInst J⟩

/-- **The native region compiler as an institution comorphism.** -/
@[expose] noncomputable def encodeComorphism (τ ε : Type) [TypeFormers τ] :
    Inst.CoHom (regionInstitution J τ ε) (iterInstitution J τ ε) where
  Φ := 𝟭 (InstrSig τ ε)
  ρ := { app := encodeCorridor central, naturality := fun {_ _} g => encodeCorridor_natural central g }

end Rooms

end Silmaril.Isotope.Institution.Acyclic.Native
