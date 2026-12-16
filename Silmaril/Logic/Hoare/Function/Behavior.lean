module

public import Silmaril.Logic.Hoare.Function.Contracts
public import Silmaril.Logic.Hoare.Fragment.Routing
import Silmaril.Proofs.Logic.Hoare.Function.Behavior

/-! # Decoding every observable exit of a fragment -/

@[expose] public section

namespace Silmaril.Logic.Hoare.Function.Representation

open Fragment

variable {A B X Y : Type*} (C : Representation A B X Y) (run : X → Behavior Y)
  (p : A → Prop) (q : A → B → Prop) (fault nonprogress : Prop)

/-- Check all relevant caller ghosts together or one at a time.
The fault and nonprogress policies are the same on both sides. -/
theorem all_lower_iff :
    (∀ x, C.lowerPre p x → (run x).all fault nonprogress (C.lowerPost p q x)) ↔
      ∀ a, p a → ∀ x, C.entry a x → (run x).all fault nonprogress (C.accepts a (q a) x) :=
  Proofs.Logic.Hoare.Function.all_lower_iff C run p q fault nonprogress

/-- The successful boundary exits include any explicitly modeled
exception payloads. Traps and nonprogress have no such payload. -/
def exits (run : X → Behavior Y) (x : X) (y : Y) : Prop := some (.returned y) ∈ (run x).val.run

/-- Separating out the relation of possible observations is exact
only when coverage and the two non-return policies are retained. -/
theorem all_lift_iff :
    (∀ x, C.lowerPre p x → (run x).all fault nonprogress (C.lowerPost p q x)) ↔
      (∀ x, C.lowerPre p x → (run x).all fault nonprogress (fun _ => True)) ∧
        C.Covers p (exits run) ∧ ∀ a, p a → C.liftPost (exits run) a ≤ q a :=
  (Proofs.Logic.Hoare.Function.all_relation_iff C run p q fault nonprogress).trans
    (and_congr_right' (C.post_iff p q (exits run)))

end Silmaril.Logic.Hoare.Function.Representation
