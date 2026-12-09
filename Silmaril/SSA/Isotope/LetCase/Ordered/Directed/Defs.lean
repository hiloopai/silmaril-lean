module

public import Silmaril.SSA.Isotope.LetCase.Ordered.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Defs

/-! # One directed primitive inequality and its trace model

`DirSig Ψ S T` extends a signature `Ψ` by two primitives `lo, hi : S → T` of the
same type. The directed theory `dirTheory` is the single inequality
`op lo t ⊑ op hi t`, for every argument `t` in every bound context.

The separator is #6781's pending-request trace model, now ordered by inclusion
of outcomes. An outcome is a return or a pending request, together with the log
of completed exchanges. Each exchange records its generator, operand and reply.
`dirModel` answers every primitive as a request of itself. In addition, `hi`
may behave as a request of `lo` at the same operand (`extra`). So `hi` has its
own outcomes plus those of `lo`.
-/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Ordered.Directed

open Silmaril.Isotope.LetCase.LocallyNameless (Tm TypedRelation)
open Structural.Finite.Stop (Val Obs Call pendingModel)
open Silmaril.Semantics.NondeterministicTrace (Tagged)

/-- A signature extended by `lo, hi : S → T`. -/
inductive DirSig (Ψ : Type) {α : Type} (S T : Ty α) : Type where
  | base (h : Ψ)
  | lo
  | hi

variable {α : Type} (Ψ : Type) [HasTy Ψ (Ty α)] (S T : Ty α)

instance : HasTy (DirSig Ψ S T) (Ty α) where
  src
    | .base h => instrSrc h
    | .lo => S
    | .hi => S
  trg
    | .base h => instrTrg h
    | .lo => T
    | .hi => T

variable {Ψ S T}

/-- The directed theory `op lo t ⊑ op hi t`. -/
def dirTheory : TypedRelation Empty (DirSig Ψ S T) (Ty α) :=
  fun {n} _ a b _ => ∃ t : Tm Empty (DirSig Ψ S T) n, a = .op .lo t ∧ b = .op .hi t

/-- The outcomes added to a primitive: `hi` may also behave as `lo`. -/
def extra : (f : DirSig Ψ S T) → Val α (instrSrc (τ := Ty α) f) →
    Set (Except (Call α (DirSig Ψ S T)) (Val α (instrTrg (τ := Ty α) f)) ×
      LetSeq.StraightLine.Structural.Log α (DirSig Ψ S T))
  | .hi, x => Tagged.outcomes (pendingModel.eval (DirSig.lo (Ψ := Ψ) (S := S) (T := T)) x)
  | _, _ => ∅

/-- The pending-request trace model with `hi` refined by `lo`. -/
def dirModel : Isotope.Semantics.InstructionModel (Val α) (DirSig Ψ S T) (Obs α (DirSig Ψ S T)) where
  eval f x := Tagged.ofOutcomes (Tagged.outcomes (pendingModel.eval f x) ∪ extra f x)

end Silmaril.Isotope.LetCase.Ordered.Directed
