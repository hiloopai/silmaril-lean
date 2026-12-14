module

public import Silmaril.Calculi.Forth.Control.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Capture.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms

/-! # Compile a named cyclic λRTL graph through positional normalization -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Control.Normalized

open Silmaril.Isotope

universe u v w
variable {F : Type v} {τ : Type w} {n : Nat} {A Φ : Type}

/-- Destructure the canonical input record and retain each external
exit of the open region. -/
def emit (ops : F → Φ) (ctx : BoundCtx τ n) (r : LambdaSSA.Region F) : Program A Φ :=
  entry ((r.packInputsDestructure ctx.toList).mapInstr ops)

/-- Failed elaboration produces no Forth code. -/
def compile? {V K : Type u} [DecidableEq V] [DecidableEq K] (ops : F → Φ)
    (g : Silmaril.SSA.LambdaRTL.CFG V K F) (exits : List K) (names : Fin n → V) (ctx : BoundCtx τ n) :
    Option (Program A Φ) :=
  (Bridge.NamedFlat.compile g exits names).map fun code => emit ops ctx code.erase

end Silmaril.Calculi.Forth.Control.Normalized
