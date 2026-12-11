module

public import Silmaril.Proofs.Numeric.Expansion.Linear.Scale.Carry
import Silmaril.Numeric.Expansion.Linear.Thms

/-! A carry bound at every remaining component and preservation of common
lower bit boundaries. Both invariants apply before output validation. -/

public section

namespace Silmaril.Proofs.Numeric.Expansion.Linear.Scale

open Silmaril.Numeric Silmaril.Numeric.Ieee754 Silmaril.Numeric.Expansion
open Integration.Packed Silmaril.Numeric.Expansion.Linear Silmaril.Numeric.Expansion.Linear.Scale
open EFT.Product (Multiple)

variable {o : Ops Binary64} {f : Fast Binary64} {a q x : Binary64} {xs zs : List Binary64}
variable {e : ℤ}

abbrev Carry (a q : Binary64) (xs : List Binary64) : Prop :=
  ∀ y ∈ xs, |val q| ≤ Q (bands.low y) * |val a|

theorem carry_next (hn : Normal o bands (x :: xs)) (h : |val q| ≤ Q (bands.high x) * |val a|) :
    Carry a q xs := fun _ hy =>
  h.trans (mul_le_mul_of_nonneg_right (mono ((List.pairwise_cons.mp hn.2).1 _ hy)) (abs_nonneg _))

private theorem order_from (b : Backend o) (g : Ordered f)
    (hn : Normal o bands xs) (hb : Carry a q xs) : OrderedFrom o f a q xs := by
  induction xs generalizing q with
  | nil => trivial
  | cons x xs ih =>
    intro p t hp ht
    have hx : val x ≠ 0 := b.observe ▸ hn.1 x (by simp)
    have hq := hb x (by simp)
    have prod := b.product _ _ _ hp
    have sum := b.sum _ _ _ ht
    have ho := step_order hx hq prod sum
    refine ⟨by rwa [b.observe], fun u hu => ?_⟩
    apply ih ⟨fun y hy => hn.1 y (by simp [hy]), (List.pairwise_cons.mp hn.2).2⟩
    exact carry_next hn (upper (g _ _ _ ho hu) (scaled_grid hx prod (endpoints hx).1.le)
      (step_bound hx hq prod sum))

theorem ordered_steps (b : Backend o) (g : Ordered f)
    (hn : Normal o bands xs) : OrderedSteps o f a xs := by
  cases xs with
  | nil => trivial
  | cons x xs =>
    intro p hp
    have hx : val x ≠ 0 := b.observe ▸ hn.1 x (by simp)
    have prod := b.product _ _ _ hp
    apply order_from b g ⟨fun y hy => hn.1 y (by simp [hy]), (List.pairwise_cons.mp hn.2).2⟩
    exact carry_next hn (upper prod (scaled_grid hx prod (endpoints hx).1.le) (product_upper hx))

abbrev Above (e : ℤ) (xs : List Binary64) : Prop := ∀ y ∈ xs, Multiple e (val y)

theorem emit_above (hx : Multiple e (val x)) (hs : Above e xs) : Above e (emit o x xs) := by
  unfold emit
  split
  · exact hs
  · simpa only [Above, List.forall_mem_cons] using And.intro hx hs

theorem from_above (b : Backend o) (g : Ordered f)
    (h : scaleFrom? o f a q xs = some zs) (hq : Multiple e (val q))
    (hx : ∀ x ∈ xs, Multiple e (val x * val a)) : Above e zs := by
  induction xs generalizing q zs with
  | nil => cases h; exact emit_above hq (by simp [Above])
  | cons x xs ih =>
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys, hy, he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    obtain ⟨ho, hf⟩ := call_iff.mp hu
    rw [b.observe] at ho
    have pm := pair_multiple (b.product _ _ _ hp) (hx x (by simp))
    have tm := pair_multiple (b.sum _ _ _ ht) (add_multiple hq pm.2)
    have um := pair_multiple (g _ _ _ ho hf) (add_multiple pm.1 tm.1)
    exact emit_above tm.2 (emit_above um.2 (ih hy um.1 (fun y h => hx y (by simp [h]))))

end Silmaril.Proofs.Numeric.Expansion.Linear.Scale
