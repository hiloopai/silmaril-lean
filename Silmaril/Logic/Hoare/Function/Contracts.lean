module

public import Silmaril.Logic.Hoare.Function.Representation
import Silmaril.Proofs.Logic.Hoare.Function.Contracts

/-! # Moving preconditions and postconditions across a call boundary -/

public section

namespace Silmaril.Logic.Hoare.Function.Representation

universe a b x y
variable {A : Type a} {B : Type b} {X : Type x} {Y : Type y} (C : Representation A B X Y)

/-- Direct image and universal inverse image are adjoint. -/
theorem pre_iff (p : A → Prop) (u : X → Prop) : C.lowerPre p ≤ u ↔ p ≤ C.liftPre u :=
  ⟨fun h a ha x e => h x ⟨a, e, ha⟩, fun h x ⟨a, e, ha⟩ => h a ha x e⟩

/-- The extra obligation is exactly coverage of the concrete outcomes
at the admitted entries. -/
theorem post_iff (p : A → Prop) (q : A → B → Prop) (r : X → Y → Prop) :
    r ≤ C.lowerPost p q ↔ C.Covers p r ∧ ∀ a, p a → C.liftPost r a ≤ q a :=
  Proofs.Logic.Hoare.Function.post_iff C p q r

theorem accepts_mono {a : A} {q q' : B → Prop} (h : q ≤ q') : C.accepts a q ≤ C.accepts a q' :=
  fun _ _ ⟨d, all⟩ => ⟨d, fun b hb => h b (all b hb)⟩

theorem lowerPost_conseq {p p' : A → Prop} {q q' : A → B → Prop} (hp : p' ≤ p) (hq : q ≤ q') :
    C.lowerPost p q ≤ C.lowerPost p' q' :=
  fun x y h a e ha => C.accepts_mono (hq a) x y (h a e (hp a ha))

/-- Necessary and sufficient for exact recovery of *all* logical
preconditions. Other encodings may still be shared. -/
theorem pre_roundtrip_iff :
    (∀ p, C.liftPre (C.lowerPre p) = p) ↔ ∀ a, ∃ x, C.Exclusive a x :=
  Proofs.Logic.Hoare.Function.pre_roundtrip_iff C

/-- Exact recovery of arbitrary postconditions with every input admitted. -/
theorem post_roundtrip_iff :
    (∀ q, C.liftPost (C.lowerPost (fun _ => True) q) = q) ↔
      ∀ a b, ∃ x y, C.Isolates a b x y :=
  Proofs.Logic.Hoare.Function.post_roundtrip_iff C

/-- Exact recovery of every fragment precondition. -/
theorem lower_lift_pre_iff :
    (∀ u, C.lowerPre (C.liftPre u) = u) ↔ ∀ x, ∃ a, C.DeterminesEntry x a :=
  Proofs.Logic.Hoare.Function.lower_lift_pre_iff C

/-- Exact recovery of *all* fragment postconditions with a fixed
logical guard. Malformed exits and unobservable clobbers can prevent
this even when every logical precondition round-trips. -/
theorem lower_lift_post_iff (p : A → Prop) :
    (∀ r, C.lowerPost p (C.liftPost r) = r) ↔
      C.Covers p (fun _ _ => True) ∧ ∀ x y, ∃ a b, p a ∧ C.DeterminesPair x y a b :=
  Proofs.Logic.Hoare.Function.lower_lift_post_iff C p

end Silmaril.Logic.Hoare.Function.Representation
