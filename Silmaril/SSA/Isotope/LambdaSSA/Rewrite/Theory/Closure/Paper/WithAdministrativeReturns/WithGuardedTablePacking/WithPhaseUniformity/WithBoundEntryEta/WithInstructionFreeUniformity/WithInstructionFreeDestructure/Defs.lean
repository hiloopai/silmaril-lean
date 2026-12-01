module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithProductDestructureReturns.Defs

/-! # Instruction-free product destructuring in the typed uniformity closure -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure

open CategoryTheory
open CfgEta.TypeCategory (returnRegion)
open Paper.RetainedLet (unpackBody unpackTerm)
open Paper.Extension.Singleton (ofType packedBoundArrow)

universe u v w
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]
  {ε : Type w} [HasEff Φ ε] (pe : ε)

/-- Move the sole product input's destructure inside a return of an
instruction-free body. The surrounding product slot is skipped by the
same binder weakening on both sides. -/
inductive DestructureReturn : VCtx τ → Region Φ → Region Φ → LCtx τ → Prop where
  | unpack {X A D : τ} {b : Tm Φ} (hb : Tm.HasType [A, X] b D)
      (pure : Paper.BoundSimulation.InstructionFree b) :
      DestructureReturn [product X A] (unpackBody (returnRegion b)) (returnRegion (unpackTerm b)) [D]

/-- Add only the instruction-free product-return seed to the existing joined
seeds, then use the original instruction-free uniformity rule. -/
def presentation : Presentation (τ := τ) (Φ := Φ) pe :=
  ⟨fun Γ r s L => Step pe Γ r s L ∨ DestructureReturn Γ r s L, Or.inl⟩

abbrev Eqv := (presentation (τ := τ) (Φ := Φ) pe).Eqv

/-- The packed arrow at an arbitrary exactly typed input and ordered exit. -/
abbrev pack {Γ : VCtx τ} {L : LCtx τ} {r : Region Φ} (hr : HasType Γ r L) :
    ofType (Eqv (Φ := Φ) pe) (packedInputType Γ) ⟶
      ofType (Eqv (Φ := Φ) pe) (packedExitType L) :=
  packedBoundArrow (Eqv (Φ := Φ) pe) hr

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.WithPhaseUniformity.WithBoundEntryEta.WithInstructionFreeUniformity.WithInstructionFreeDestructure
