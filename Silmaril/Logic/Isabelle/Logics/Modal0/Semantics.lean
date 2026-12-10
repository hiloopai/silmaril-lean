module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Rules

@[expose] public section

/-! # Kripke semantics of the ordered judgments -/

namespace Silmaril.Logic.Isabelle.Logics.Modal0

variable (M : Modal.Model atoms) (w : M.World)

/-- Positive and negative halves of a sequent counterexample. -/
def Pos (L : Context) : Prop := ∀ p ∈ L, p.holds M w
def Neg (R : Context) : Prop := ∀ p ∈ R, ¬ p.holds M w

/-- In a counterexample to the assembled sequent, none of the *pending*
diamonds or refuted boxes can be witnessed at the current world. -/
def PiHolds (L X R Y B D : Context) : Prop :=
  Pos M w (L ++ X ++ B) → Neg M w (R ++ Y ++ D) →
    (∀ p, Form.dia p ∈ X → ¬ p.holds M w) ∧ (∀ p, Form.box p ∈ Y → p.holds M w)

/-- Whole sequent premises are global within one model. -/
def sat {k : Frame} (m : Model k) : Judgment → Prop
  | .seq L R => ∀ v, LK0.Holds (fun p => p.holds m.val v) (L, R)
  | .star s G H => Star k s G H
  | .pi L X R Y B D => ∀ v, PiHolds m.val v L X R Y B D

/-- Equivalence to native modal truth at every choice of point. -/
theorem sat_seq {k : Frame} (m : Model k) (L R : Context) :
    sat m (.seq L R) ↔ ∀ v, (Form.lower (S := atoms) (Form.sequent L R)).Holds m.val v :=
  forall_congr' fun v => ((Form.holds_lower m.val _ v).trans (Form.holds_sequent m.val L R v)).symm

end Silmaril.Logic.Isabelle.Logics.Modal0
