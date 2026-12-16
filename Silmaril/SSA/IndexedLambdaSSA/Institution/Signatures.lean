module

public import Silmaril.SSA.IndexedLambdaSSA.Institution.Thms
public import Silmaril.SSA.IndexedProducts.Signatures
public import Silmaril.SSA.IndexedProducts.Presentations

/-!
# Source and target types written with indexed constructors

A signature arrow preserves the effect and the *expanded* source and target
of each opcode. Distinct spellings of the same interface are isomorphic.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Signatures

open CategoryTheory CategoryTheory.Limits Silmaril.Logic.Institution
open Silmaril.Isotope
open Silmaril.Isotope.Institution (InstrSig)
open Silmaril.Isotope.Institution.Acyclic
open IndexedProducts (Shape Split)

universe u v s m n

variable {α τ τ' ε : Type u}

/-- Recode types without changing the opcode carrier or effect assignments. -/
def recode (f : τ → τ') (P : InstrSig τ ε) : InstrSig τ' ε :=
  @InstrSig.mk _ _ P.Instr ⟨f ∘ P.hasTy.src, f ∘ P.hasTy.trg⟩ P.hasEff

def split (p : Profile) (α ε : Type u) : Split (InstrSig (Shape p α) ε) (InstrSig (Ty α) ε) where
  expand := recode Shape.expand
  quote := recode (Shape.quote p)
  expand_quote P := congrArg₂
    (fun a b => @InstrSig.mk _ _ P.Instr ⟨a, b⟩ P.hasEff)
    (funext fun i => Shape.expand_quote p (P.hasTy.src i))
    (funext fun i => Shape.expand_quote p (P.hasTy.trg i))

abbrev Sign (p : Profile) (α ε : Type u) := (split p α ε).Sign

def equivalence (p : Profile) (α ε : Type u) : Sign p α ε ≌ InstrSig (Ty α) ε :=
  (split p α ε).signatureEquivalence

/-- Use raw types in the signature and normalized types in term judgments. -/
def reindex (p : Profile) (K : InstrSig (Ty α) ε ⥤ Room.{s,m,n}) : Sign p α ε ⥤ Room.{s,m,n} :=
  (equivalence p α ε).functor ⋙ K

def reindexIso (p : Profile) {I K : InstrSig (Ty α) ε ⥤ Room.{s,m,n}} (e : I ≅ K) :
    reindex p I ≅ (equivalence p α ε).functor ⋙ K :=
  (split p α ε).reindexIso e

/-- Compare reindexed profiles by expanding one signature and quoting into the other. -/
def compare (p q : Profile) {I K : InstrSig (Ty α) ε ⥤ Room.{s,m,n}} (e : I ≅ K) :
    reindex p I ≅ ((equivalence p α ε).trans (equivalence q α ε).symm).functor ⋙ reindex q K :=
  reindexIso p e ≪≫ Functor.isoWhiskerLeft (equivalence p α ε).functor
    ((equivalence q α ε).invFunIdAssoc K).symm

noncomputable section

variable {κ η : Type}
variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J] (p q : Profile)

def regionIso :
    reindex p (Institution.regionInst J p) ≅
      (equivalence p κ η).functor ⋙ Native.regionInst J :=
  reindexIso p (Institution.regionIso J p)

def regionCompare :
    reindex p (Institution.regionInst J p) ≅
      ((equivalence p κ η).trans (equivalence q κ η).symm).functor ⋙
        reindex q (Institution.regionInst J q) :=
  compare p q (Institution.regionCompare J p q)

def iterIso :
    reindex p (Institution.iterInst J p) ≅
      (equivalence p κ η).functor ⋙ Native.iterInst J :=
  reindexIso p (Institution.iterIso J p)

def iterCompare :
    reindex p (Institution.iterInst J p) ≅
      ((equivalence p κ η).trans (equivalence q κ η).symm).functor ⋙
        reindex q (Institution.iterInst J q) :=
  compare p q (Institution.iterCompare J p q)

end

end Silmaril.SSA.IndexedLambdaSSA.Signatures
