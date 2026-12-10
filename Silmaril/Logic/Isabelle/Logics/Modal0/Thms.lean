module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Completeness
public import Silmaril.Logic.Isabelle.Logics.Modal0.Quotation
import Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Consequences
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

/-- Strict inclusion of *object sequent theorems*, despite incomparable raw families. -/
theorem hierarchy :
    theorems (.regular .t) ⊂ theorems (.regular .s4) ∧
    theorems (.regular .s4) ⊂ theorems (.regular .s43) ∧
    theorems (.regular .s43) ⊂ theorems .literal :=
  Proofs.Logic.Isabelle.Logics.Modal0.hierarchy

variable {k : Frame} {p q : Formula}

theorem formula_complete (p : Formula) :
    Derives (.regular k) [] [] [p] ↔ ∀ m : Model k, ∀ w, p.holds m.val w :=
  Proofs.Logic.Isabelle.Logics.Modal0.formula_complete p

/-- The formula-context consequence of LK0's iff reflection is admissible,
including under modalities. No equality of syntax trees is asserted. -/
theorem replace (h : Derives (.regular k) [] [] [Form.iff p q]) (t : Form (Option Nat)) :
    Derives (.regular k) [] [] [Form.iff (t.plug p) (t.plug q)] :=
  Proofs.Logic.Isabelle.Logics.Modal0.replace h t

theorem duality (k : Frame) (p : Formula) :
    Derives (.regular k) [] [] [Form.iff (.dia p) (.neg (.box (.neg p)))] := by
  apply (formula_complete _).mpr
  simp [Form.iff, Form.holds]

/-- Covers every native K sentence over the chosen alphabet. -/
theorem embed_complete (p : Modal.Formula atoms) :
    Derives (.regular k) [] [] [Form.embed p] ↔ ∀ m : Model k, Modal.Sat m.val p := by
  rw [complete]
  simp [Modal.Sat, translate, Form.holds_lower, Form.sequent, Form.holds, Form.top, Form.holds_embed]

end Silmaril.Logic.Isabelle.Logics.Modal0
