module

public import Silmaril.Calculi.CompiledInstitution.Annotated
public import Silmaril.SSA.CalculusInstitution.Examples

/-! Exact syntax collisions, a typed non-image and relational countermodels. -/

@[expose] public section
namespace Silmaril.SSA.CompiledInstitution.Examples

open _root_.SSA (Sig Eff Tm)
open Calculi.SSABridge
open CalculusInstitution.Examples (bits constants collapse bitInterp spin diverges powerset_iff)
open Backend (iter region)

variable (S : Sig) (ε : Eff)

/-- Two case equations with the same interface but different unused
summand types in their scrutinees. -/
def hidden (A : S.Ty) : Source ε S :=
  ⟨([], .unit), .case (.inr (A := A) .unit) .unit .unit, .unit⟩

theorem erasure_collision (b : Backend) :
    hidden S ε .unit ≠ hidden S ε .zero ∧
      b.compile (hidden S ε .unit) = b.compile (hidden S ε .zero) := by
  refine ⟨fun h => ?_, by cases b <;> rfl⟩
  cases h

/-- Exactly the lost summand distinguishes the two native typing derivations. -/
theorem annotated_separated :
    Annotated.compile (hidden S ε .unit) ≠ Annotated.compile (hidden S ε .zero) :=
  fun h => (erasure_collision S ε iter).1 ((Annotated.equations ε S).injective h)

def nested : Source ε S := ⟨([], .unit), .let_ (.let_ .unit .unit) .unit, .unit⟩

def sequential : Source ε S := ⟨([], .unit), .let_ .unit (.let_ .unit .unit), .unit⟩

/-- CPS loses grouping even after all intermediate types have been erased. -/
theorem cps_collision :
    iter.compile (nested S ε) ≠ iter.compile (sequential S ε) ∧
      region.compile (nested S ε) = region.compile (sequential S ε) := by
  refine ⟨fun h => ?_, rfl⟩
  cases h

def immediate : Region S := .br 0 .unit

theorem immediate_typed : (immediate S).HasType [] [typeCode (B := S.Base) .unit] :=
  .br rfl .unit

/-- All jumps in a compiled region pass a variable. -/
theorem immediate_not_image : immediate S ∉ region.Side ε S ([], .unit) := by
  rintro ⟨a, h⟩
  have k : (toRegion a).VariableBranches := Isotope.Morphism.IterSSA.compile_variableBranches _ _ .br
  change toRegion a = immediate S at h
  rw [h] at k; cases k

def bitModel : Model.{0} bits := ⟨(), bitInterp⟩

theorem spin_separated (b : Backend) : ¬ b.test bitModel (b.compile spin) :=
  fun h => diverges ((powerset_iff bitInterp _ _).mpr ((b.test_compile bitModel spin).mp h))

theorem constants_separated (b : Backend) : ¬ b.test bitModel (b.compile constants) := by
  simp only [b.test_compile, holds, constants, _root_.SSA.Interp.interp_pure, _root_.SSA.Interp.interpP]; intro h
  have same : ({false} : Set Bool) = {true} := congrFun h PUnit.unit
  simp at same

/-- Identifying the two opcodes makes the equation true after reduct. -/
theorem constants_collapsed (b : Backend) (M : Model bits) :
    b.test (M.restrict collapse) (b.compile constants) := by
  rw [← b.satisfaction, ← b.natural, b.test_compile]
  rfl

end Silmaril.SSA.CompiledInstitution.Examples
