module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Phi.TraceReplay.Defs
import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Phi.TraceReplay.Comparison

/-! # Ordered trace completeness for checked conventional φ lowerings

The original source uses the predecessor-snapshot evaluator. After
versioning and exact typed packing, the flat rank readback compares that
evaluator with the native ranked arrow in the same ordered trace model.
The faithful packed observation retains the position of every exit,
including distinct exits of the same payload type. Completeness applies
to native rewrite derivations between the literal ranked lowerings.
-/

public section

namespace Silmaril.Isotope.Bridge.NamedFlat.Phi.TraceReplay

open LambdaSSA (Region)
open LambdaSSA.Acyclic.Positional.Capture (ReplayEqv)
open LambdaSSA.Acyclic.Positional.Capture.Composition.Handled.Institution (RankedValid sig traceRegionModel)
open LambdaSSA.Semantics.Categorical (ctxObj)
open LetCase.Structural.Finite (StructuralContext)
open LetSeq.StraightLine.Structural.Categorical (traceJ traceTypes)
open NamedFlat.Phi.SourceTyping (external)
open NamedFlat.Phi.SourceReadback (recount)
open Silmaril.Isotope.Institution.Acyclic.Captured (denoteRanked ranked_trace_iff_lowering_replay
  rankedValid_iff_lowering_replay)
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

variable {Φ : Type} [LetCase.Structural.Finite.Signature Φ]
  {V K : Type} [DecidableEq V] [DecidableEq K]
  {n : Nat} {β : BoundCtx (Ty Empty) n} {exits : List (Option K)} {exitType : Option K → Ty Empty}
  {s t : Source Φ V K β exits exitType}

local notation "L" => List.ofFn (external exits exitType)
local notation "J" => traceJ (α := Empty) (Φ := Φ)

/-- At a typed argument the conventional primitive records the actual
structural request and all of its typed replies. -/
theorem primitive_compatible (f : Φ) (a : Ty.denote Atoms (instrSrc f)) :
    primitive Φ f (Semantics.encodeValue Atoms (instrSrc f) a) =
      ((LetSeq.StraightLine.Structural.model (α := Empty) (Φ := Φ)).eval f a >>= fun b =>
        pure (Semantics.encodeValue Atoms (instrTrg f) b)) :=
  primitive_compatible_proof f a

/-- Successful packing preserves the original conventional execution
at the same input and ordered exits in the structural trace model. -/
theorem orderedTrace_eq_flat (a : Checked s) (input : ctxObj (traceTypes Empty) β.toList) :
    s.orderedTrace input =
      LambdaSSA.Semantics.Erasure.region failure failure (primitive Φ) (inputEnv β input)
        (recount a.count a.flat.val).erase :=
  source_flat_proof a input

/-- The conventional evaluator and the actual ranked arrow agree at the
faithful encoding of their ordered exits, retaining both tag and payload. -/
theorem orderedTrace_eq_ranked (a : Checked s) (input : ctxObj (traceTypes Empty) β.toList) :
    (s.orderedTrace input >>= fun out => pure (Region.packedExitValue out.1 out.2)) =
      a.rankedTrace input :=
  source_ranked_proof a input

/-- Both source trace arrows can be compared at the common exact native
ranked interface. The packed observation is faithful in both directions. -/
theorem orderedTrace_iff_ranked (a : Checked s) (b : Checked t) :
    s.orderedTrace = t.orderedTrace ↔
      a.rankedArrow = b.rankedArrow :=
  orderedTrace_iff_ranked_proof a b

/-- A semantic equality of the conventional programs is equivalent to
native replay on their literal ranked lowerings. The input interface
must have an inhabited structural shape at each slot. -/
theorem orderedTrace_iff_lowering_replay (a : Checked s) (b : Checked t) (input : StructuralContext β) :
    s.orderedTrace = t.orderedTrace ↔
      ReplayEqv false β.toList a.lowered b.lowered L :=
  (orderedTrace_iff_ranked a b).trans (ranked_trace_iff_lowering_replay (equation a b) input)

/-- Validity of the produced ranked entries in the existing supported
categorical class is equivalent to equality of the conventional traces. -/
theorem rankedValid_iff_orderedTrace (a : Checked s) (b : Checked t) (input : StructuralContext β) :
    RankedValid false (equation a b) ↔ s.orderedTrace = t.orderedTrace :=
  (rankedValid_iff_lowering_replay (equation a b) input).trans (orderedTrace_iff_lowering_replay a b input).symm

end Silmaril.Isotope.Bridge.NamedFlat.Phi.TraceReplay
