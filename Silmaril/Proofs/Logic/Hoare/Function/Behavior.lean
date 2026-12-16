module

public import Silmaril.Logic.Hoare.Function.Contracts
public import Silmaril.Logic.Hoare.Fragment.Routing

/-! # Contract guards and boundary observations -/

public section

namespace Silmaril.Proofs.Logic.Hoare.Function

open Silmaril.Logic.Hoare.Function Silmaril.Logic.Hoare.Fragment

variable {A B X Y : Type*} (C : Representation A B X Y) (run : X → Behavior Y)
  (p : A → Prop) (q : A → B → Prop) (fault nonprogress : Prop)

theorem all_lower_iff :
    (∀ x, C.lowerPre p x → (run x).all fault nonprogress (C.lowerPost p q x)) ↔
      ∀ a, p a → ∀ x, C.entry a x → (run x).all fault nonprogress (C.accepts a (q a) x) := by
  constructor
  · intro h a ha x e
    exact (run x).all_mono _ _ (fun y k => k a e ha) (h x ⟨a, e, ha⟩)
  · rintro h x ⟨a, e, ha⟩ (_ | (_ | _)) seen
    · exact h a ha x e _ seen
    · exact fun b eb hb => h b hb x eb _ seen
    · exact h a ha x e _ seen

theorem all_relation_iff :
    (∀ x, C.lowerPre p x → (run x).all fault nonprogress (C.lowerPost p q x)) ↔
      (∀ x, C.lowerPre p x → (run x).all fault nonprogress (fun _ => True)) ∧
        (fun x y => some (.returned y) ∈ (run x).val.run) ≤ C.lowerPost p q := by
  constructor
  · intro h
    exact ⟨fun x hx => (run x).all_mono _ _ (fun _ _ => trivial) (h x hx),
      fun x y seen a e ha => h x ⟨a, e, ha⟩ _ seen a e ha⟩
  · rintro ⟨policy, ok⟩ x hx (_ | (_ | _)) seen
    · exact policy x hx _ seen
    · exact ok x _ seen
    · exact policy x hx _ seen

end Silmaril.Proofs.Logic.Hoare.Function
