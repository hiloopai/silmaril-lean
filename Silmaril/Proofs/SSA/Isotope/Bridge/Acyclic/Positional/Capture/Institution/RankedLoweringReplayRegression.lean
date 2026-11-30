module

import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Replay.Thms

namespace Silmaril.Isotope.Institution.Acyclic.Captured.RankedLoweringExample

open LambdaSSA.Acyclic (Operand)
open LambdaSSA.Acyclic.Positional.Capture (Table ReplayEqv)
open LambdaSSA.Acyclic.Positional.Capture.Composition.Handled.Institution
  (sig Derivable RankedValid derivable_iff rankedValid_of_derivable
    sat_iff_denoteRanked traceRegionModel trace_supported)
open LetCase.LocallyNameless (Equiv)
open LetCase.Structural.Finite (Context Types)
open LetCase.Structural.Reply (Γ₀)
open LetSeq.StraightLine.Structural.Categorical (traceJ)
open scoped LetCase.Structural.Finite LetSeq.StraightLine.Structural

inductive Op where
  | poll

instance : LetCase.Structural.Finite.Signature Op :=
  ⟨fun _ => .unit, fun _ => .sum .unit .unit⟩

private abbrev input : Context 0 := .nil
private abbrev exits : List Types := [.unit, .unit]

private def graph : Table Op input exits 0 where
  types _ := .unit
  block _ := .case ⟨.op .poll (.bv 0), .op .bv⟩ (.exit (i := 0) rfl) (.exit (i := 1) rfl)

private def direct : RankedEntry Op input exits :=
  ⟨0, graph, rfl, 0, ⟨.unit, .unit⟩⟩

private def bound : RankedEntry Op input exits :=
  ⟨0, graph, rfl, 0, ⟨.let₁ .unit (.bv 0), .let₁ .unit .bv⟩⟩

private def sentence : RankedEquation (sig Op) := ⟨⟨0, input, exits⟩, direct, bound⟩

-- The exact original graph issues a request and dispatches the two
-- possible replies to exits 0 and 1, whose types coincide.
example : (graph.block 0).toSSA =
    .case (.op Op.poll (.var 0)) (.br 1 (.var 0)) (.br 2 (.var 0)) := rfl

private theorem emitted_derivable : Derivable false (grammarCase (readGrammar sentence)) := by
  apply (derivable_iff false sentence).2
  exact .let₁ (Equiv.letEta .unit).symm
    (.refl ((graph.compileAt direct.checked 0 .base).encode.toLetCase.2.toHasType))

private theorem original_trace_eq :
    denoteRanked (traceJ (α := Empty) (Φ := Op)) (traceRegionModel Op) direct =
      denoteRanked (traceJ (α := Empty) (Φ := Op)) (traceRegionModel Op) bound :=
  (sat_iff_denoteRanked (traceRegionModel Op) sentence).mp
    (rankedValid_of_derivable sentence emitted_derivable (traceJ (α := Empty) (Φ := Op))
      (traceRegionModel Op) trace_supported)

private theorem literal_replay :
    ReplayEqv false input.toList (RankedEntry.toFiniteExit (P := sig Op) direct).toSSA
      (RankedEntry.toFiniteExit (P := sig Op) bound).toSSA exits :=
  (ranked_trace_iff_lowering_replay sentence .nil).mp original_trace_eq

example : RankedValid false sentence :=
  (rankedValid_iff_lowering_replay sentence .nil).mpr literal_replay

-- The replay witnesses equality of distinct raw regions.
example : (RankedEntry.toFiniteExit (P := sig Op) direct).toSSA ≠
    (RankedEntry.toFiniteExit (P := sig Op) bound).toSSA := by
  intro eq
  cases eq

end Silmaril.Isotope.Institution.Acyclic.Captured.RankedLoweringExample
