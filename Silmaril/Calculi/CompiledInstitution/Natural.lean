module

public import Silmaril.Calculi.CompiledInstitution.Defs
import Silmaril.Proofs.Calculi.CompiledInstitution.Natural

/-! Signature change acts on raw instructions, without source readback. -/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution

open CategoryTheory CalculusInstitution
open _root_.SSA (Sig Eff Tm)
open Calculi.SSABridge (toIter toRegion)
open Isotope.Morphism

variable {S T : Sig} {ε : Eff} {Γ : _root_.SSA.Ctx S} {A : S.Ty}

/-- Natural even in an arbitrary continuation and variable assignment. -/
theorem compile_map {Φ Ψ : Type} (g : Φ → Ψ) {n} (t : Isotope.LetIter.LocallyNameless.Tm Empty Φ n)
    (ρ : IterSSA.Vars Empty n) (k : Isotope.LambdaSSA.Region Φ) :
    (IterSSA.compile t ρ k).mapInstr g = IterSSA.compile (t.mapInstr g) ρ (k.mapInstr g) :=
  Proofs.compile_map g t ρ k

theorem iter_map (f : SigMap S T) (a : Tm S ε Γ A) :
    HEq (toIter (f.tm a)) ((toIter a).mapInstr (opcode f)) :=
  Proofs.iter_map f a

theorem region_map (f : SigMap S T) (a : Tm S ε Γ A) :
    toRegion (f.tm a) = (toRegion a).mapInstr (opcode f) :=
  Proofs.region_map f a

namespace Backend

variable (b : Backend) {j : Index S}

theorem emit_map (f : SigMap S T) (a : Tm S ε j.1 j.2) :
    b.emit (j := reindex f j) (f.tm a) = b.relabel f (b.emit a) := by
  cases b
  · exact eq_of_heq ((iter_map f a).trans (cast_heq ..).symm)
  · exact region_map f a

def mapSide (f : SigMap S T) (x : b.Side ε S j) : b.Side ε T (reindex f j) :=
  ⟨b.relabel f x.val, by
    obtain ⟨a, ha⟩ := x.property
    exact ⟨f.tm a, (b.emit_map f a).trans (congrArg (b.relabel f) ha)⟩⟩

def map (f : SigMap S T) (e : b.Target ε S) : b.Target ε T :=
  ⟨reindex f e.judgment, b.mapSide f e.lhs, b.mapSide f e.rhs⟩

theorem compile_onto (ε : Eff) (S : Sig) : Function.Surjective (b.compile (ε := ε) (S := S)) := by
  rintro ⟨j, ⟨_, a, rfl⟩, ⟨_, c, rfl⟩⟩
  exact ⟨⟨j, a, c⟩, rfl⟩

theorem natural (f : SigMap S T) (e : Source ε S) :
    b.compile (f.equation e) = b.map f (b.compile e) :=
  congrArg₂ (Equation.mk (L := b.language ε) (reindex f e.judgment))
    (Subtype.ext (b.emit_map f e.lhs)) (Subtype.ext (b.emit_map f e.rhs))

def action (ε : Eff) : Action (b.language ε) where
  map := b.map
  map_id e := by
    obtain ⟨p, rfl⟩ := b.compile_onto ε _ e
    erw [← b.natural, SigMap.equation_id]
  map_comp f g e := by
    obtain ⟨p, rfl⟩ := b.compile_onto ε _ e
    erw [← b.natural, ← b.natural, ← b.natural, SigMap.equation_comp]

def compilation (ε : Eff) : (Inlined.iterAction ε).equations ⟶ (b.action ε).equations where
  app _ := ↾b.compile
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (b.natural f)

end Backend
end Silmaril.SSA.CompiledInstitution
