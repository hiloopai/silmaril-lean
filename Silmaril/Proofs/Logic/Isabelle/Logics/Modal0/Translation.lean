module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Modal0

open CategoryTheory Silmaril.Logic Silmaril.Logic.Isabelle.Logics.Modal0
variable {S T : Modal.Signature}

theorem holds_lower (M : Modal.Model S) (p : Form S.Atom) (w : M.World) :
    p.lower.Holds M w ↔ p.holds M w := by
  induction p generalizing w with
  | atom _ | bot => rfl
  | imp _ _ h g => exact imp_congr (h w) (g w)
  | box _ h => exact forall_congr' fun v => imp_congr_right fun _ => h v
  | neg _ h => exact not_congr (h w)
  | conj _ _ h g | disj _ _ h g =>
    simp only [Form.lower, Modal.Formula.Holds, Form.holds, h, g]
    grind
  | dia p h =>
    simp only [Form.lower, Modal.Formula.Holds, Form.holds, h]
    change (¬ ∀ v, M.accessible w v → ¬ p.holds M v) ↔ _
    push Not
    rfl

theorem holds_sequent (M : Modal.Model S) (L R : List (Form S.Atom)) (w : M.World) :
    (Form.sequent L R).holds M w ↔ ((∀ p ∈ L, p.holds M w) → ∃ q ∈ R, q.holds M w) := by
  have hl : (L.foldr Form.conj Form.top).holds M w ↔ ∀ p ∈ L, p.holds M w := by
    induction L <;> simp_all [Form.holds, Form.top]
  have hr : (R.foldr Form.disj Form.bot).holds M w ↔ ∃ p ∈ R, p.holds M w := by
    induction R <;> simp_all [Form.holds]
  exact imp_congr hl hr

end Silmaril.Proofs.Logic.Isabelle.Logics.Modal0
