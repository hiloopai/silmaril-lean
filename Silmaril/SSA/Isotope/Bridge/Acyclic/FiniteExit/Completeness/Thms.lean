module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FiniteExit.Categorical.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Native.Comparison.Thms
import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FiniteExit.Completeness

/-! # Categorical completeness at native finite exits

The ordered trace model reflects equality of native finite-exit arrows into
the existing captured replay relation. The primitive interfaces and every
input slot have inhabited finite structural types. The full ordered label
list is kept at the conclusion.
-/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit

open Positional.Capture (ReplayEqv)
open LetCase.Structural.Finite (Context Types StructuralContext)
open LetSeq.StraightLine.Structural.Categorical (traceJ traceTypes traceInstructions)
open LambdaSSA.Semantics.Categorical (denoteRegion)
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

variable {Φ : Type} [LetCase.Structural.Finite.Signature Φ] {n : Nat} {β : Context n} {L : LCtx Types}

/-- Equal native finite-exit arrows in the ordered trace model have a derivation
between the original regions in the existing typed replay closure. -/
theorem replay_of_trace (input : StructuralContext β) (p q : FiniteExit Φ L β)
    (eq : let := traceInstructions (α := Empty) (Φ := Φ)
          denoteRegion (traceJ (α := Empty) (Φ := Φ)) (traceTypes Empty) p.toSSA_hasType =
            denoteRegion (traceJ (α := Empty) (Φ := Φ)) (traceTypes Empty) q.toSSA_hasType) :
    ReplayEqv false β.toList p.toSSA q.toSSA L :=
  replay_of_trace_proof input p q eq

/-- Native finite-exit replay is equivalent to equality in the ordered trace
model for the finite structural primitive signature and input context. -/
theorem replay_iff_trace (input : StructuralContext β) (p q : FiniteExit Φ L β) :
    ReplayEqv false β.toList p.toSSA q.toSSA L ↔
      (let := traceInstructions (α := Empty) (Φ := Φ)
       denoteRegion (traceJ (α := Empty) (Φ := Φ)) (traceTypes Empty) p.toSSA_hasType =
         denoteRegion (traceJ (α := Empty) (Φ := Φ)) (traceTypes Empty) q.toSSA_hasType) :=
  replay_iff_trace_proof input p q

end Silmaril.Isotope.LambdaSSA.Acyclic.FiniteExit
