module

public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Ordered.Defs
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Thms
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Order.Thms

/-! # Proofs: ordered native region and compiled LetIter rooms -/

public section

namespace Silmaril.Isotope.Institution.Acyclic.Native.Ordered

open CategoryTheory CategoryTheory.Limits
open LambdaSSA.Semantics.Categorical (denoteRegion)
open LetIter.Semantics.Categorical (denote)
open LetIter.LocallyNameless renaming Derivation → IDer

variable {τ ε : Type} [TypeFormers τ] {P Q S : InstrSig τ ε}

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)

namespace OrderedProofs

theorem functor_ext_from_discrete {M D : Type*} [Category* M] [IsDiscrete M]
    [Category* D] {F G : M ⥤ D} (h : ∀ K, F.obj K = G.obj K) : F = G := by
  refine Functor.ext_of_iso (NatIso.ofComponents (fun K => eqToIso (h K)) ?_) h (fun _ => rfl)
  intro K L f
  obtain rfl := obj_ext_of_isDiscrete f
  have hf : f = 𝟙 K := Subsingleton.elim _ _
  subst f
  simp

theorem mapRegionEquation_id (e : RegionEquation P) : mapRegionEquation (𝟙 P) e = e := by
  obtain ⟨i, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := e
  change (⟨i, ⟨r.mapInstr id, _⟩, ⟨r'.mapInstr id, _⟩⟩ : RegionEquation P) = _
  simp only [LambdaSSA.Region.mapInstr_id]

theorem mapRegionEquation_comp (f : P ⟶ Q) (g : Q ⟶ S) (e : RegionEquation P) :
    mapRegionEquation (f ≫ g) e = mapRegionEquation g (mapRegionEquation f e) := by
  obtain ⟨i, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := e
  change (⟨i, ⟨r.mapInstr (g.instr ∘ f.instr), _⟩, ⟨r'.mapInstr (g.instr ∘ f.instr), _⟩⟩ : RegionEquation S) =
    ⟨i, ⟨(r.mapInstr f.instr).mapInstr g.instr, _⟩, ⟨(r'.mapInstr f.instr).mapInstr g.instr, _⟩⟩
  simp only [LambdaSSA.Region.mapInstr_comp]

theorem mapIterEquation_id (e : IterEquation P) : mapIterEquation (𝟙 P) e = e := by
  refine Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
  · exact LetIter.LocallyNameless.Tm.mapInstr_id _
  · exact LetIter.LocallyNameless.Tm.mapInstr_id _

theorem mapIterEquation_comp (f : P ⟶ Q) (g : Q ⟶ S) (e : IterEquation P) :
    mapIterEquation (f ≫ g) e = mapIterEquation g (mapIterEquation f e) := by
  refine Sigma.ext rfl (heq_of_eq (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
  · exact (LetIter.LocallyNameless.Tm.mapInstr_comp f.instr g.instr _).symm
  · exact (LetIter.LocallyNameless.Tm.mapInstr_comp f.instr g.instr _).symm

section Rooms

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] {J : V ⥤ C} [StrongElgotFreydCategory J]

instance regionDiscrete (P : InstrSig τ ε) : IsDiscrete (orderedRegionRoom J P).Mod where
  subsingleton _ _ :=
    (ShrinkHoms.inverse.{0} (Discrete (OrderedRegionModel J P))).map_injective.subsingleton
  eq_of_hom f :=
    congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk)
      (Discrete.eq_of_hom ((ShrinkHoms.inverse.{0} (Discrete (OrderedRegionModel J P))).map f))

instance iterDiscrete (P : InstrSig τ ε) : IsDiscrete (orderedIterRoom J P).Mod where
  subsingleton _ _ :=
    (ShrinkHoms.inverse.{0} (Discrete (OrderedIterModel J P))).map_injective.subsingleton
  eq_of_hom f :=
    congrArg (ShrinkHoms.toShrinkHoms ∘ Discrete.mk)
      (Discrete.eq_of_hom ((ShrinkHoms.inverse.{0} (Discrete (OrderedIterModel J P))).map f))

theorem regionLe_map_iff (g : P ⟶ Q) (K : OrderedRegionModel J Q) (e : RegionInequality P) :
    RegionLe J K (mapRegionEquation g e) ↔ RegionLe J ⟨K.model.reduct g, K.order⟩ e := by
  let _ := K.order.ord
  change (letI := K.model.instructions; denoteRegion J K.model.types (mapRegionSide g e.2.1).2) ≤
      (letI := K.model.instructions; denoteRegion J K.model.types (mapRegionSide g e.2.2).2) ↔
    (letI := restrictInstructions g K.model.instructions; denoteRegion J K.model.types e.2.1.2) ≤
      (letI := restrictInstructions g K.model.instructions; denoteRegion J K.model.types e.2.2.2)
  rw [K.model.denoteRegion_reduct g e.2.1.2, K.model.denoteRegion_reduct g e.2.2.2]
  rfl

theorem iterLe_map_iff (g : P ⟶ Q) (K : OrderedIterModel J Q) (e : IterInequality P) :
    IterLe J K (mapIterEquation g e) ↔ IterLe J ⟨IterModel.reduct g K.model, K.order⟩ e := by
  let _ := K.order.ord
  constructor
  · intro h da db
    change (letI := restrictInstructions g K.model.val.instructions; denote J K.model.val.types da) ≤
      (letI := restrictInstructions g K.model.val.instructions; denote J K.model.val.types db)
    rw [← denote_relabel g K.model.val.instructions da, ← denote_relabel g K.model.val.instructions db]
    exact h _ _
  · intro h da' db'
    obtain ⟨da⟩ := LetIter.LocallyNameless.Derivation.ofHasType e.2.1.2
    obtain ⟨db⟩ := LetIter.LocallyNameless.Derivation.ofHasType e.2.2.2
    have hab := h da db
    change (letI := restrictInstructions g K.model.val.instructions; denote J K.model.val.types da) ≤
      (letI := restrictInstructions g K.model.val.instructions; denote J K.model.val.types db) at hab
    rw [← denote_relabel g K.model.val.instructions da, ← denote_relabel g K.model.val.instructions db] at hab
    change (letI := K.model.val.instructions; denote J K.model.val.types da') ≤
      (letI := K.model.val.instructions; denote J K.model.val.types db')
    rw [K.model.2 da' (relabel g da), K.model.2 db' (relabel g db)]
    exact hab

theorem encodeLe_iff [FreydCategory.CentralUnit J]
    (central : ∀ X : V, PremonoidalCategory.IsCentral
      (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
        (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv))
    (K : OrderedIterModel J P) (e : RegionInequality P) :
    IterLe J K (encodeEquation e) ↔ RegionLe J ⟨K.model.val, K.order⟩ e := by
  let _ := K.order.ord
  let _ := K.model.val.instructions
  let _ := K.model.val.coherent
  obtain ⟨d0⟩ := LetIter.LocallyNameless.Derivation.ofHasType (encodeEquation e).2.1.2
  obtain ⟨d1⟩ := LetIter.LocallyNameless.Derivation.ofHasType (encodeEquation e).2.2.2
  have key := Morphism.SSAIter.denoteRegion_le_iff J K.model.val.types K.order.laws.comp_mono central
    K.model.2 e.2.1.scoped e.2.2.scoped e.2.1.2 e.2.2.2 d0 d1
  constructor
  · intro h
    exact key.2 (h d0 d1)
  · intro h da db
    change denote J K.model.val.types da ≤ denote J K.model.val.types db
    rw [K.model.2 da d0, K.model.2 db d1]
    exact key.1 h

end Rooms

end OrderedProofs

end Silmaril.Isotope.Institution.Acyclic.Native.Ordered
