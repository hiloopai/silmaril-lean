module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Laws
import Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Frames
import Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Derivations

public section

/-! # Independent frame correspondences and separating sequents -/

namespace Silmaril.Logic.Isabelle.Logics.Modal0

variable {W : Type} {R : W → W → Prop}

theorem onFrameT : OnFrame R (lawT (.atom 0)) ↔ ∀ w, R w w :=
  Proofs.Logic.Isabelle.Logics.Modal0.onFrameT

theorem onFrame4 : OnFrame R (law4 (.atom 0)) ↔ ∀ w u v, R w u → R u v → R w v :=
  Proofs.Logic.Isabelle.Logics.Modal0.onFrame4

theorem onFrame3 : OnFrame R (law3 (.atom 0) (.atom 1)) ↔ Connected R :=
  Proofs.Logic.Isabelle.Logics.Modal0.onFrame3

theorem not_four : ¬ Derives (.regular .t) [] [] [law4 (.atom 0)] :=
  Proofs.Logic.Isabelle.Logics.Modal0.not_four

theorem not_three : ¬ Derives (.regular .s4) [] [] [law3 (.atom 0) (.atom 1)] :=
  Proofs.Logic.Isabelle.Logics.Modal0.not_three

theorem consistent (k : Frame) : ¬ Derives (.regular k) [] [] [] :=
  Proofs.Logic.Isabelle.Logics.Modal0.consistent k

theorem proves_mono {a b : Calculus} (h : axioms a ≤ axioms b) {j} (p : Proves a j) :
    Proves b j :=
  Proofs.Logic.Isabelle.Logics.Modal0.proves_mono h p

/-- S4 does not extend the raw T family. Its star judgments keep their boxes. -/
theorem t_not_le (k : Frame) (h : k ≠ .t) : ¬ axioms (.regular .t) ≤ axioms (.regular k) :=
  fun e => Proofs.Logic.Isabelle.Logics.Modal0.star_distinct k h
    (proves_mono e (Proofs.Logic.Isabelle.Logics.Modal0.takeAll .left [.bot]))

theorem s4_not_le_t : ¬ axioms (.regular .s4) ≤ axioms (.regular .t) :=
  fun h => not_four (proves_mono h (four (by decide) _))

theorem guarded_not_le_s4 : ¬ axioms (.regular .s43) ≤ axioms (.regular .s4) :=
  fun h => not_three (proves_mono h (linearity _ _))

theorem literal_not_le (k : Frame) : ¬ axioms .literal ≤ axioms (.regular k) :=
  fun h => consistent k (proves_mono h (collapse [] []))

end Silmaril.Logic.Isabelle.Logics.Modal0
