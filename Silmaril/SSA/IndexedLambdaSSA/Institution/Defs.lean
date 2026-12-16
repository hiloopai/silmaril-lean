module

public import Silmaril.SSA.IndexedLambdaSSA.Substitution.Thms
public import Silmaril.SSA.IndexedLambdaSSA.Institution.Presentation
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Thms
public import Silmaril.SSA.Isotope.Bridge.RegionIter.Institution.Ordered.Thms

/-!
# Institutions of typed λSSA and LetIter presentations

The signature category is the existing category of typed instruction maps.
Carriers of equations are independently typed surface programs, identified
exactly when their binary expansions agree.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Institution

open CategoryTheory CategoryTheory.Limits Silmaril.Logic.Institution
open Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.Institution.Acyclic
open IndexedProducts (Split)

variable (p : Profile) {τ ε : Type} [TypeFormers τ] (P : InstrSig τ ε)

abbrev RegionSide (i : Native.NativeIndex τ) :=
  { r : Region p P.Instr // Region.Typed i.ctx.toList r (List.ofFn i.exits) }

abbrev IterSide (i : Theory.TypingIndex τ) :=
  { a : Iter p Empty P.Instr i.depth // Iter.Typed Ctx.nil i.bound a i.result }

def regionSplit (i : Native.NativeIndex τ) : Split (RegionSide p P i) (Native.RegionSide P i) where
  expand r := ⟨r.1.expand, r.2.expand⟩
  quote r := ⟨Region.quote p r.1, Region.typed_quote p r.2⟩
  expand_quote r := Subtype.ext (Region.expand_quote p r.1)

def iterSplit (i : Theory.TypingIndex τ) : Split (IterSide p P i) (Native.IterSide P i) where
  expand a := ⟨a.1.expand, a.2.expand⟩
  quote a := ⟨Iter.quote p a.1, Iter.typed_quote p a.2⟩
  expand_quote a := Subtype.ext (Iter.expand_quote p a.1)

abbrev RegionEquation := Σ i, (regionSplit p P i).Classes × (regionSplit p P i).Classes
abbrev IterEquation := Σ i, (iterSplit p P i).Classes × (iterSplit p P i).Classes

def regionEquations : RegionEquation p P ≃ Native.RegionEquation P :=
  Equiv.sigmaCongrRight fun i => Equiv.prodCongr (regionSplit p P i).equiv (regionSplit p P i).equiv

def iterEquations : IterEquation p P ≃ Native.IterEquation P :=
  Equiv.sigmaCongrRight fun i => Equiv.prodCongr (iterSplit p P i).equiv (iterSplit p P i).equiv

variable {p P} {Q : InstrSig τ ε}

def RegionSide.map (f : P ⟶ Q) {i} (a : RegionSide p P i) : RegionSide p Q i :=
  ⟨a.1.mapInstr f.instr, a.2.mapInstr ⟨f.source, f.target⟩⟩

def IterSide.map (f : P ⟶ Q) {i} (a : IterSide p P i) : IterSide p Q i :=
  ⟨a.1.mapInstr f.instr, a.2.mapInstr ⟨f.source, f.target⟩⟩

def RegionSide.equate {i} (a b : RegionSide p P i) : RegionEquation p P :=
  ⟨i, (regionSplit p P i).classOf a, (regionSplit p P i).classOf b⟩

def IterSide.equate {i} (a b : IterSide p P i) : IterEquation p P :=
  ⟨i, (iterSplit p P i).classOf a, (iterSplit p P i).classOf b⟩

noncomputable section

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (p : Profile)

def regionInst : InstrSig τ ε ⥤ Room.{0,0,1} :=
  present (Native.regionInst J) (regionEquations p)

def regionIso : regionInst (τ := τ) (ε := ε) J p ≅ Native.regionInst J :=
  toBinary (Native.regionInst J) (regionEquations p)

def iterInst : InstrSig τ ε ⥤ Room.{0,0,1} :=
  present (Native.iterInst J) (iterEquations p)

def iterIso : iterInst (τ := τ) (ε := ε) J p ≅ Native.iterInst J :=
  toBinary (Native.iterInst J) (iterEquations p)

def orderedRegionInst : InstrSig τ ε ⥤ Room.{0,0,1} :=
  present (Native.Ordered.orderedRegionInst J) (regionEquations p)

def orderedRegionIso : orderedRegionInst (τ := τ) (ε := ε) J p ≅ Native.Ordered.orderedRegionInst J :=
  toBinary (Native.Ordered.orderedRegionInst J) (regionEquations p)

def orderedIterInst : InstrSig τ ε ⥤ Room.{0,0,1} :=
  present (Native.Ordered.orderedIterInst J) (iterEquations p)

def orderedIterIso : orderedIterInst (τ := τ) (ε := ε) J p ≅ Native.Ordered.orderedIterInst J :=
  toBinary (Native.Ordered.orderedIterInst J) (iterEquations p)

end

end Silmaril.SSA.IndexedLambdaSSA.Institution
