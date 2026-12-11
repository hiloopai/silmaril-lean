module

public import Silmaril.Logic.Isabelle.Logics.Modal0.Completeness
import Silmaril.Proofs.Logic.Isabelle.Logics.Modal0.Frames

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Modal0

open Silmaril.Logic Silmaril.Logic.Isabelle.Logics.Modal0

variable {k : Frame} {p q : Formula}

theorem hierarchy :
    theorems (.regular .t) ⊂ theorems (.regular .s4) ∧
    theorems (.regular .s4) ⊂ theorems (.regular .s43) ∧
    theorems (.regular .s43) ⊂ theorems .literal := by
  refine ⟨lt_of_le_not_ge ?_ ?_, lt_of_le_not_ge ?_ ?_, lt_of_le_not_ge ?_ ?_⟩
  · rintro ⟨L, R⟩ h
    exact (complete L R).mpr fun m =>
      (complete L R).mp h ⟨m.val, m.property.1, by simp, by simp⟩
  · exact fun h => not_four (h (a := ([], [law4 (.atom 0)])) (four (by decide) _))
  · rintro ⟨L, R⟩ h
    exact (complete L R).mpr fun m =>
      (complete L R).mp h ⟨m.val, m.property.1, fun _ => m.property.2.1 (by decide), by simp⟩
  · exact fun h => not_three (h (a := ([], [law3 (.atom 0) (.atom 1)])) (linearity _ _))
  · exact fun s _ => collapse s.1 s.2
  · exact fun h => consistent .s43 (h (a := ([], [])) (collapse [] []))

theorem formula_complete (p : Formula) :
    Derives (.regular k) [] [] [p] ↔ ∀ m : Model k, ∀ w, p.holds m.val w := by
  rw [complete, ← pointed_valid]
  simp [Entails, globalTruth, translate, Form.holds_lower, Form.sequent, Form.holds, Form.top]

private theorem plug (m : Model k) (h : ∀ w, p.holds m.val w ↔ q.holds m.val w)
    (t : Form (Option Nat)) (w : m.val.World) :
    (t.plug p).holds m.val w ↔ (t.plug q).holds m.val w := by
  induction t generalizing w with
  | atom a => cases a <;> simp [Form.plug, h]
  | bot => rfl
  | neg _ a => exact not_congr (a w)
  | conj _ _ a b => exact and_congr (a w) (b w)
  | disj _ _ a b => exact or_congr (a w) (b w)
  | imp _ _ a b => exact imp_congr (a w) (b w)
  | box _ a => exact forall_congr' fun v => imp_congr_right fun _ => a v
  | dia _ a => exact exists_congr fun v => and_congr_right fun _ => a v

theorem replace (h : Derives (.regular k) [] [] [Form.iff p q]) (t : Form (Option Nat)) :
    Derives (.regular k) [] [] [Form.iff (t.plug p) (t.plug q)] := by
  apply (formula_complete _).mpr
  intro m w
  have a := (formula_complete _).mp h m
  have b := plug m (fun v => Iff.intro (a v).1 (a v).2) t w
  exact ⟨b.mp, b.mpr⟩

end Silmaril.Proofs.Logic.Isabelle.Logics.Modal0
