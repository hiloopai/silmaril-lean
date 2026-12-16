module

public import Silmaril.Logic.Hoare.Function.Representation

/-! # Entailment and exact round trips for an ABI representation -/

public section

namespace Silmaril.Proofs.Logic.Hoare.Function

open Silmaril.Logic.Hoare.Function

universe a b x y
variable {A : Type a} {B : Type b} {X : Type x} {Y : Type y} (C : Representation A B X Y)

theorem post_iff (p : A → Prop) (q : A → B → Prop) (r : X → Y → Prop) :
    r ≤ C.lowerPost p q ↔ C.Covers p r ∧ ∀ a, p a → C.liftPost r a ≤ q a := by
  constructor
  · intro h
    refine ⟨fun a x y ha e hr => (h x y hr a e ha).1, ?_⟩
    rintro a ha b ⟨x, y, e, hr, d⟩
    exact (h x y hr a e ha).2 b d
  · rintro ⟨cover, image⟩ x y hr a e ha
    exact ⟨cover a x y ha e hr, fun b d => image a ha b ⟨x, y, e, hr, d⟩⟩

theorem pre_roundtrip_iff :
    (∀ p, C.liftPre (C.lowerPre p) = p) ↔ ∀ a, ∃ x, C.Exclusive a x := by
  constructor
  · intro h a
    by_contra no
    have k : C.liftPre (C.lowerPre (· ≠ a)) a := by
      intro x e
      by_contra missing
      apply no
      exact ⟨x, e, fun a' e' => Classical.byContradiction fun ne => missing ⟨a', e', ne⟩⟩
    rw [h] at k
    exact k rfl
  · intro h p
    funext a
    apply propext
    constructor
    · intro k
      obtain ⟨x, e, unique⟩ := h a
      obtain ⟨a', e', yes⟩ := k x e
      exact unique a' e' ▸ yes
    · exact fun ha x e => ⟨a, e, ha⟩

theorem post_roundtrip_iff :
    (∀ q, C.liftPost (C.lowerPost (fun _ => True) q) = q) ↔
      ∀ a b, ∃ x y, C.Isolates a b x y := by
  constructor
  · intro h a b
    let q := fun i j => i = a ∧ j = b
    have k : C.liftPost (C.lowerPost (fun _ => True) q) a b := by rw [h]; exact ⟨rfl, rfl⟩
    obtain ⟨x, y, e, all, d⟩ := k
    refine ⟨x, y, ⟨e, ?_⟩, d, fun b' d' => ((all a e trivial).2 b' d').2⟩
    intro a' e'
    obtain ⟨⟨b', d'⟩, each⟩ := all a' e' trivial
    exact (each b' d').1
  · intro h q
    funext a b
    apply propext
    constructor
    · rintro ⟨x, y, e, all, d⟩
      exact (all a e trivial).2 b d
    · intro yes
      obtain ⟨x, y, ⟨e, unique⟩, d, onlyB⟩ := h a b
      refine ⟨x, y, e, ?_, d⟩
      intro a' e' _
      rw [unique a' e']
      exact ⟨⟨b, d⟩, fun b' d' => (onlyB b' d').symm ▸ yes⟩

theorem lower_lift_pre_iff :
    (∀ u, C.lowerPre (C.liftPre u) = u) ↔ ∀ x, ∃ a, C.DeterminesEntry x a := by
  constructor
  · intro h x
    have k : C.lowerPre (C.liftPre (· = x)) x := by rw [h]
    exact k
  · intro h u
    funext x
    apply propext
    constructor
    · rintro ⟨a, e, each⟩
      exact each x e
    · intro yes
      obtain ⟨a, e, unique⟩ := h x
      exact ⟨a, e, fun x' e' => (unique x' e').symm ▸ yes⟩

theorem lower_lift_post_iff (p : A → Prop) :
    (∀ r, C.lowerPost p (C.liftPost r) = r) ↔
      C.Covers p (fun _ _ => True) ∧ ∀ x y, ∃ a b, p a ∧ C.DeterminesPair x y a b := by
  constructor
  · intro h
    have cover : C.Covers p (fun _ _ => True) := by
      intro a x y ha e _
      have k : C.lowerPost p (C.liftPost (fun _ _ => True)) x y := by rw [h]; trivial
      exact (k a e ha).1
    refine ⟨cover, ?_⟩
    intro x y
    by_contra no
    let r := fun i j => ¬ (i = x ∧ j = y)
    have k : C.lowerPost p (C.liftPost r) x y := by
      intro a e ha
      refine ⟨cover a x y ha e trivial, ?_⟩
      intro b d
      by_contra missing
      apply no
      exact ⟨a, b, ha, e, d, fun i j ei dj =>
        Classical.byContradiction fun ne => missing ⟨i, j, ei, ne, dj⟩⟩
    rw [h] at k
    exact k ⟨rfl, rfl⟩
  · rintro ⟨cover, each⟩ r
    funext x y
    apply propext
    constructor
    · intro k
      obtain ⟨a, b, ha, e, d, unique⟩ := each x y
      obtain ⟨i, j, ei, hr, dj⟩ := (k a e ha).2 b d
      obtain ⟨rfl, rfl⟩ := unique i j ei dj
      exact hr
    · exact fun hr a e ha => ⟨cover a x y ha e trivial, fun b d => ⟨x, y, e, hr, d⟩⟩

end Silmaril.Proofs.Logic.Hoare.Function
