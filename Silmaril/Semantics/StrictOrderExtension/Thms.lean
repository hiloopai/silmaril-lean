module

public import Silmaril.Semantics.StrictOrderExtension.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Set.Finite.Basic
import Silmaril.Proofs.Semantics.StrictOrderExtension.Basic

/-!
# Extending a strict order by one pair: laws

* `addPair` contains `r` and `(a, b)`; it is transitive when `r` is, and irreflexive
  when `r` is a strict order and `b` does not lie weakly below `a`.
* `transGen_iff_addPair`: `addPair r a b` is the transitive closure of `r ∪ {(a, b)}`.
* `addPair_iff_of_rel`: on an `x` whose weak `r`-predecessors of `a` all lie below `b`,
  the extension adds nothing.
* `exists_maximal_of_finite`: a nonempty finite set has an `r`-maximal element.
* `exists_total_extension`: on a finite type, a property of relations that can always
  orient one more incomparable pair holds of some total extension. This is the
  finite iteration behind Cor. 2.5 of arXiv:1711.00931v4.
-/

public section

namespace Silmaril.Semantics.StrictOrderExtension

universe u

variable {α : Type u} {r : α → α → Prop} {a b x y : α}

theorem rel_addPair (h : r x y) : addPair r a b x y := Or.inl h

theorem addPair_left_right : addPair r a b a b := Or.inr ⟨Or.inl rfl, Or.inl rfl⟩

theorem addPair_mono {s : α → α → Prop} (h : ∀ x y, r x y → s x y) :
    addPair r a b x y → addPair s a b x y :=
  Proofs.Semantics.StrictOrderExtension.addPair_mono (r := r) h

theorem addPair_trans (htr : ∀ {x y z}, r x y → r y z → r x z) {z : α} :
    addPair r a b x y → addPair r a b y z → addPair r a b x z :=
  Proofs.Semantics.StrictOrderExtension.addPair_trans (r := r) htr

theorem addPair_irrefl (hirr : ∀ x, ¬ r x x) (htr : ∀ {x y z}, r x y → r y z → r x z)
    (hba : ¬ (b = a ∨ r b a)) (x : α) : ¬ addPair r a b x x :=
  Proofs.Semantics.StrictOrderExtension.addPair_irrefl (r := r) hirr htr hba x

/-- `<_ab` is the transitive closure of `r ∪ {(a, b)}`. -/
theorem transGen_iff_addPair (htr : ∀ {x y z}, r x y → r y z → r x z) :
    Relation.TransGen (fun x y => r x y ∨ (x = a ∧ y = b)) x y ↔ addPair r a b x y :=
  Proofs.Semantics.StrictOrderExtension.transGen_iff_addPair (r := r) htr

/-- If everything weakly below `a` that `x` reaches is already below `b`, the
extension relates `x` to nothing new. -/
theorem addPair_iff_of_rel (htr : ∀ {x y z}, r x y → r y z → r x z)
    (hx : (x = a ∨ r x a) → r x b) : addPair r a b x y ↔ r x y :=
  Proofs.Semantics.StrictOrderExtension.addPair_iff_of_rel (r := r) htr hx

/-- A nonempty finite set has an `r`-maximal element when `r` is a strict order. -/
theorem exists_maximal_of_finite (hirr : ∀ x, ¬ r x x)
    (htr : ∀ {x y z}, r x y → r y z → r x z) {S : Set α} (hS : S.Finite)
    (hne : S.Nonempty) : ∃ m ∈ S, ∀ x ∈ S, ¬ r m x :=
  Proofs.Semantics.StrictOrderExtension.exists_maximal_of_finite (r := r) hirr htr hS hne

/-- Finite iteration of one-pair extensions: if every relation with property `Good`
can be extended, within `Good`, to orient any given incomparable pair, then every
`Good` relation on a finite type has a total `Good` extension. -/
theorem exists_total_extension [Finite α] (Good : (α → α → Prop) → Prop)
    (step : ∀ r, Good r → ∀ a b, a ≠ b → ¬ r a b → ¬ r b a →
      ∃ r', Good r' ∧ (∀ x y, r x y → r' x y) ∧ (r' a b ∨ r' b a))
    (r : α → α → Prop) (hr : Good r) :
    ∃ r', Good r' ∧ (∀ x y, r x y → r' x y) ∧ Total r' :=
  Proofs.Semantics.StrictOrderExtension.exists_total_extension Good step r hr

end Silmaril.Semantics.StrictOrderExtension
