module

import Silmaril.Prelude.Recognizer.Thms

namespace Silmaril.Recognizer

-- Constant recognizers disagree everywhere. They have no common functional
-- upper bound, although each graph separately is functional.
example (R : Unit → Bool → Prop) (a : graph (fun _ => some true) ≤ R)
    (b : graph (fun _ => some false) ≤ R) : ¬ FunctionalOn (fun _ => True) R :=
  fun h => Bool.noConfusion (h trivial (a () true rfl) (b () false rfl))

-- Projection can introduce a spurious candidate if used backwards.
example : project (fun _ : Bool => ()) (graph (fun _ : Unit => some true)) () () ∧
    ¬ graph (fun _ : Unit => some true) () false :=
  ⟨⟨true, rfl, rfl⟩, by simp [graph]⟩

-- The empty family still has a meet, with exactly the envelope's pairs.
example (E : Nat → Nat → Prop) (Ps : Empty → Profile E) (x y : Nat) :
    (⨅ i, Ps i).val x y ↔ E x y := by
  rw [Profile.iInf_apply]
  simp

end Silmaril.Recognizer
