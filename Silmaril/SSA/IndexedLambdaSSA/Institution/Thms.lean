module

public import Silmaril.SSA.IndexedLambdaSSA.Institution.Defs

/-! # Relabelling, profile comparison and categorical compilation -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Institution

open CategoryTheory CategoryTheory.Limits Silmaril.Logic.Institution
open Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.Institution.Acyclic

variable {τ ε : Type} [TypeFormers τ] {P Q : InstrSig τ ε}

theorem regionEquations_map {p : Profile} (f : P ⟶ Q) {i} (a b : RegionSide p P i) :
    regionEquations p Q ((a.map f).equate (b.map f)) =
      Native.mapRegionEquation f (regionEquations p P (a.equate b)) :=
  congrArg₂ (fun x y : Native.RegionSide Q i => (⟨i, x, y⟩ : Native.RegionEquation Q))
    (Subtype.ext (Region.expand_mapInstr f.instr a.1)) (Subtype.ext (Region.expand_mapInstr f.instr b.1))

theorem iterEquations_map {p : Profile} (f : P ⟶ Q) {i} (a b : IterSide p P i) :
    iterEquations p Q ((a.map f).equate (b.map f)) =
      Native.mapIterEquation f (iterEquations p P (a.equate b)) :=
  congrArg₂ (fun x y : Native.IterSide Q i => (⟨i, x, y⟩ : Native.IterEquation Q))
    (Subtype.ext (Iter.expand_mapInstr f.instr a.1)) (Subtype.ext (Iter.expand_mapInstr f.instr b.1))

noncomputable section

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (p q : Profile)

theorem regionInst_map (f : P ⟶ Q) {i} (a b : RegionSide p P i) :
    ((regionInst J p).map f).sen (a.equate b) = (a.map f).equate (b.map f) :=
  (regionEquations p Q).injective
    ((map_expand (Native.regionInst J) (regionEquations p) f _).trans
      (regionEquations_map f a b).symm)

def regionCompare :
    regionInst (τ := τ) (ε := ε) J p ≅ regionInst J q :=
  regionIso J p ≪≫ (regionIso J q).symm

theorem iterInst_map (f : P ⟶ Q) {i} (a b : IterSide p P i) :
    ((iterInst J p).map f).sen (a.equate b) = (a.map f).equate (b.map f) :=
  (iterEquations p Q).injective
    ((map_expand (Native.iterInst J) (iterEquations p) f _).trans
      (iterEquations_map f a b).symm)

def iterCompare :
    iterInst (τ := τ) (ε := ε) J p ≅ iterInst J q :=
  iterIso J p ≪≫ (iterIso J q).symm

omit [FreydCategory.CentralUnit J] in
theorem orderedRegionInst_map (f : P ⟶ Q) {i} (a b : RegionSide p P i) :
    ((orderedRegionInst J p).map f).sen (a.equate b) = (a.map f).equate (b.map f) :=
  (regionEquations p Q).injective
    ((map_expand (Native.Ordered.orderedRegionInst J) (regionEquations p) f _).trans
      (regionEquations_map f a b).symm)

def orderedRegionCompare :
    orderedRegionInst (τ := τ) (ε := ε) J p ≅ orderedRegionInst J q :=
  orderedRegionIso J p ≪≫ (orderedRegionIso J q).symm

omit [FreydCategory.CentralUnit J] in
theorem orderedIterInst_map (f : P ⟶ Q) {i} (a b : IterSide p P i) :
    ((orderedIterInst J p).map f).sen (a.equate b) = (a.map f).equate (b.map f) :=
  (iterEquations p Q).injective
    ((map_expand (Native.Ordered.orderedIterInst J) (iterEquations p) f _).trans
      (iterEquations_map f a b).symm)

def orderedIterCompare :
    orderedIterInst (τ := τ) (ε := ε) J p ≅ orderedIterInst J q :=
  orderedIterIso J p ≪≫ (orderedIterIso J q).symm

/-- Transport the existing categorical compiler, retaining its diagonal-centrality hypothesis. -/
def encode (central : ∀ X : V, PremonoidalCategory.IsCentral
    (J.map (LetIter.ProofRelevant.Semantics.Categorical.duplicate X) ≫
      (Functor.StrongPremonoidal.tensorIso (J := J) X X).inv)) :
    Inst.CoHom ⟨InstrSig τ ε, regionInst J p⟩ ⟨InstrSig τ ε, iterInst J q⟩ :=
  (IndexedProducts.coInsIso (regionIso J p)).hom ≫
    Native.encodeComorphism central τ ε ≫ (IndexedProducts.coInsIso (iterIso J q)).inv

end

end Silmaril.SSA.IndexedLambdaSSA.Institution
