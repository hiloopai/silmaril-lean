module

public import Silmaril.SSA.IndexedLambdaSSA.Nested.Transport

/-!
# Typed nested-region institutions of stateful outcomes

Use equality for equivalence of may-outcomes or inclusion for directed
validation. Both rooms use the existing common context and exit profile.
The indexed room interprets the written syntax on every representative.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Nested.Typed

open CategoryTheory Silmaril.Isotope
open Silmaril.Logic.Institution (Room)
open Isotope.Institution (InstrSig)
open Isotope.Institution.Acyclic
open LambdaSSA.Semantics (Env)
open IndexedLambdaSSA.Institution (RegionSide RegionEquation regionSplit regionEquations)

universe v w
variable {τ ε : Type} [TypeFormers τ] {P Q S : InstrSig τ ε} {i : Native.NativeIndex τ}
  {α : Type v} {σ : Type w}

def classRun {p : Profile} (M : Model α σ P) (env : Env α) :
    (regionSplit p P i).Classes → Outcomes σ (Jump α) :=
  Quotient.lift (fun a => (machine M).region env a.val) fun a b h =>
    (machine_eq M env a.val).trans
      ((congrArg (fun x : Native.RegionSide P i => binaryRun M env x.val) h).trans (machine_eq M env b.val).symm)

theorem classRun_eq {p : Profile} (M : Model α σ P) (env : Env α) (a : (regionSplit p P i).Classes) :
    classRun M env a = binaryRun M env ((regionSplit p P i).equiv a).val :=
  Quotient.inductionOn a (fun a => machine_eq M env a.val)

variable (test : Outcomes σ (Jump α) → Outcomes σ (Jump α) → Prop)

def binaryRoom (P : InstrSig τ ε) : Room where
  Sen := Native.RegionEquation P
  Mod := Cat.of (Model α σ P)
  Sat M e := ∀ env, test (binaryRun M env e.2.1.val) (binaryRun M env e.2.2.val)

def corridor (g : P ⟶ Q) : binaryRoom test P ⟶ binaryRoom test Q where
  sen := Native.mapRegionEquation g
  mod := reductFunctor α σ g
  sat M e := forall_congr' fun env => iff_of_eq (congrArg₂ test
    (binary_reduct g M env e.2.1.val) (binary_reduct g M env e.2.2.val))

theorem map_id (e : Native.RegionEquation P) : Native.mapRegionEquation (𝟙 P) e = e := by
  rcases e with ⟨i, a, b⟩
  exact congrArg₂ (fun x y : Native.RegionSide P i => (⟨i, x, y⟩ : Native.RegionEquation P))
    (Subtype.ext (LambdaSSA.Region.mapInstr_id _)) (Subtype.ext (LambdaSSA.Region.mapInstr_id _))

theorem map_comp (f : P ⟶ Q) (g : Q ⟶ S) (e : Native.RegionEquation P) :
    Native.mapRegionEquation (f ≫ g) e = Native.mapRegionEquation g (Native.mapRegionEquation f e) := by
  rcases e with ⟨i, a, b⟩
  exact congrArg₂ (fun x y : Native.RegionSide S i => (⟨i, x, y⟩ : Native.RegionEquation S))
    (Subtype.ext (LambdaSSA.Region.mapInstr_comp f.instr g.instr a.val).symm)
    (Subtype.ext (LambdaSSA.Region.mapInstr_comp f.instr g.instr b.val).symm)

def binary : InstrSig τ ε ⥤ Room where
  obj := binaryRoom test
  map g := corridor test g
  map_id _ := Room.hom_ext (funext map_id) rfl
  map_comp f g := Room.hom_ext (funext (map_comp f g)) rfl

variable (p : Profile)

def indexedRoom (P : InstrSig τ ε) : Room where
  Sen := RegionEquation p P
  Mod := Cat.of (Model α σ P)
  Sat M e := ∀ env, test (classRun M env e.2.1) (classRun M env e.2.2)

/-- Compare all models and environments, including ill-shaped inputs. -/
theorem satisfaction (M : Model α σ P) (e : RegionEquation p P) :
    (indexedRoom test p P).Sat M e ↔ (binaryRoom test P).Sat M (regionEquations p P e) :=
  forall_congr' fun env => iff_of_eq (congrArg₂ test (classRun_eq M env e.2.1) (classRun_eq M env e.2.2))

def roomIso (P : InstrSig τ ε) : indexedRoom test p P ≅ binaryRoom test P :=
  IndexedProducts.roomIso (regionEquations p P) (Iso.refl _) (fun M e => (satisfaction test p M e).symm)

def indexed : InstrSig τ ε ⥤ Room :=
  (binary test).copyObj (indexedRoom test p) (fun P => (roomIso test p P).symm)

/-- The inverse quotes both sides and takes their identical-expansion
classes. On models and their inclusion arrows both directions are identities. -/
def iso : indexed (τ := τ) (ε := ε) test p ≅ binary test :=
  ((binary test).isoCopyObj (indexedRoom test p) (fun P => (roomIso test p P).symm)).symm

theorem model_reduct (g : P ⟶ Q) : ((indexed test p).map g).mod = reductFunctor α σ g := rfl

theorem map_equate (g : P ⟶ Q) (a b : RegionSide p P i) :
    ((indexed test p).map g).sen (a.equate b) = (a.map g).equate (b.map g) :=
  (regionEquations p Q).injective
    (((regionEquations p Q).apply_symm_apply _).trans (Institution.regionEquations_map g a b).symm)

theorem sat_equate (M : Model α σ P) (a b : RegionSide p P i) :
    ((indexed test p).obj P).Sat M (a.equate b) ↔
      ∀ env, test ((machine M).region env a.val) ((machine M).region env b.val) := Iff.rfl

/-- Recode primitive types while retaining the opcodes and effects.
The common context and ordered exits in each sentence are normalized. -/
def signatureIso {κ : Type} :
    Signatures.reindex p (indexed (τ := Ty κ) (ε := ε) test p) ≅
      (Signatures.equivalence p κ ε).functor ⋙ binary test :=
  Signatures.reindexIso p (iso test p)

def compare {κ : Type} (q : Profile) :
    Signatures.reindex p (indexed (τ := Ty κ) (ε := ε) test p) ≅
      ((Signatures.equivalence p κ ε).trans (Signatures.equivalence q κ ε).symm).functor ⋙
        Signatures.reindex q (indexed test q) :=
  Signatures.compare p q (iso test p ≪≫ (iso test q).symm)

end Silmaril.SSA.IndexedLambdaSSA.Nested.Typed
