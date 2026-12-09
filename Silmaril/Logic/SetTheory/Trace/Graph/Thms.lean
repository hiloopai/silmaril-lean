module

public import Silmaril.Logic.SetTheory.Trace.Graph.Defs
public import Silmaril.Logic.SetTheory.Trace.Thms
import Silmaril.Proofs.Logic.SetTheory.TraceGraph

@[expose] public section

/-!
# `ZFSet` meaning of the object-level graph trace sentence

For arbitrary `I`, `R` and `F`, `graphTrace I R F` is true in Lean's `ZFSet` exactly when some
finite `Run` of some length starts in `I` and ends in `F`. Equivalently, it is true when some
bounded `Trace.sentence I R F k` is true. Scoped ZFC soundness turns a derivation of the closed
sentence into an actual finite run.
-/

namespace Silmaril.Logic.SetTheory.Inductive.Trace.Graph

universe u

open Formula

/-- Exact `ZFSet` semantics of the internal-length trace sentence. -/
theorem holds_graphTrace (I : Formula 1) (R : Formula 2) (F : Formula 1) :
    Formula.holds (M := ZFSet.{u}) (graphTrace I R F) ↔
      ∃ (m : Nat) (x : ZFSet.{u}), Holds I Fin.elim0 x ∧
        Run (Step R Fin.elim0) (Holds F Fin.elim0) m x :=
  Proofs.holds_graphTrace I R F

/-- The internal-length sentence holds iff one of the bounded unfoldings holds. -/
theorem holds_graphTrace_iff_exists_sentence (I : Formula 1) (R : Formula 2) (F : Formula 1) :
    Formula.holds (M := ZFSet.{u}) (graphTrace I R F) ↔
      ∃ k, Formula.holds (M := ZFSet.{u}) (sentence I R F k) := by
  simp only [holds_graphTrace, holds_sentence]

/-- A scoped ZFC derivation of `graphTrace I R F` yields an actual finite run in `ZFSet`. -/
theorem run_of_derivation_graphTrace {I F : Formula 1} {R : Formula 2}
    (d : ZFC.Derivation [] (graphTrace I R F)) :
    ∃ (m : Nat) (x : ZFSet.{0}), Holds I Fin.elim0 x ∧
      Run (Step R Fin.elim0) (Holds F Fin.elim0) m x :=
  (holds_graphTrace I R F).1 (Theorems.zfc_zfset_sound d Fin.elim0 (by simp))

/-- If no finite run exists in `ZFSet`, scoped ZFC does not derive the graph trace sentence. -/
theorem not_derivable_graphTrace {I F : Formula 1} {R : Formula 2}
    (h : ¬ ∃ (m : Nat) (x : ZFSet.{0}), Holds I Fin.elim0 x ∧
      Run (Step R Fin.elim0) (Holds F Fin.elim0) m x) :
    ¬ Nonempty (ZFC.Derivation [] (graphTrace I R F)) :=
  fun ⟨d⟩ => h (run_of_derivation_graphTrace d)

end Silmaril.Logic.SetTheory.Inductive.Trace.Graph
