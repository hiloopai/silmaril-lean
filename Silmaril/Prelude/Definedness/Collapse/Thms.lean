module

public import Silmaril.Prelude.Definedness.Collapse.Defs
public import Silmaril.Prelude.Definedness.Split.Thms
public import Mathlib.Order.Antisymmetrization
import Silmaril.Proofs.Prelude.Definedness.Collapse

/-! # Laws of the collapse

* **Equality.** `mk x = mk y` iff `x = y` or both are undefined; for a defined `x`, iff `x = y`.
* **Definedness.** `mk` preserves both strata, and the collapse has a unique undefined value.
* **Universal property.** `lift f` is the only map out of the collapse through which `f`
  factors.
* **Injectivity.** `mk` is injective iff there is at most one undefined value.
* **Agreement.** A reflexive relation `r` (a setoid, or mutual `≤` in a preorder) is the
  collapse iff it relates all undefined values, separates the defined values and relates no
  defined value to an undefined one. If it only relates all undefined values, its quotient is
  a quotient of the collapse through `toQuotient`, which may further identify defined values:
  `toQuotient` is injective exactly when separation and no-crossing hold as well.
-/

public section

namespace Silmaril

universe u v

variable {α : Type u} [HasDefinedness α]

namespace Collapse

/-! ## Equality and definedness -/

/-- Exact equality in the collapse. -/
theorem mk_eq_mk_iff {x y : α} : mk x = mk y ↔ x = y ∨ (IsUndefined x ∧ IsUndefined y) :=
  Proofs.Prelude.Definedness.Collapse.mk_eq_mk_iff

theorem mk_eq_mk_iff_of_isDefined {x y : α} (hx : IsDefined x) : mk x = mk y ↔ x = y :=
  mk_eq_mk_iff.trans ⟨fun h => h.elim id fun h => absurd hx h.1, Or.inl⟩

theorem mk_eq_mk_of_isUndefined {x y : α} (hx : IsUndefined x) (hy : IsUndefined y) :
    mk x = mk y :=
  mk_eq_mk_iff.2 (Or.inr ⟨hx, hy⟩)

theorem mk_surjective : Function.Surjective (mk : α → Collapse α) := fun q =>
  Quotient.inductionOn q fun a => ⟨a, rfl⟩

@[simp] theorem isDefined_mk {a : α} : IsDefined (mk a) ↔ IsDefined a := Iff.rfl

theorem preservesDefinedness_mk : PreservesDefinedness (mk : α → Collapse α) :=
  ⟨fun _ h => h, fun _ h => h⟩

/-- The collapse has a unique undefined value. -/
theorem uniqueUndefined : UniqueUndefined (Collapse α) := fun p q hp hq => by
  induction p using ind with | h x => ?_
  induction q using ind with | h y => ?_
  exact mk_eq_mk_of_isUndefined hp hq

/-- `mk` is injective iff there is at most one undefined value. -/
theorem mk_injective_iff :
    Function.Injective (mk : α → Collapse α) ↔ Subsingleton (UndefinedValues α) :=
  Proofs.Prelude.Definedness.Collapse.mk_injective_iff

/-! ## Universal property -/

section Lift

variable {β : Sort v} {f : α → β} {hf : UndefinedRelated fun x y => f x = f y}

@[simp] theorem lift_mk (a : α) : lift f hf (mk a) = f a := rfl

theorem lift_comp_mk : lift f hf ∘ mk = f := rfl

theorem hom_ext {g h : Collapse α → β} (H : ∀ a, g (mk a) = h (mk a)) : g = h :=
  funext fun q => Quotient.inductionOn q H

theorem lift_unique {g : Collapse α → β} (hg : ∀ a, g (mk a) = f a) : g = lift f hf :=
  hom_ext hg

end Lift

/-! ## Option and sum shapes -/

section Option

variable [DecidablePred (IsDefined : α → Prop)] (u : UndefinedValues α)

@[simp] theorem equivOption_mk_of_isDefined {a : α} (h : IsDefined a) :
    equivOption u (mk a) = some ⟨a, h⟩ :=
  toOption_mk_of_isDefined h

@[simp] theorem equivOption_mk_of_isUndefined {a : α} (h : IsUndefined a) :
    equivOption u (mk a) = none :=
  toOption_mk_of_isUndefined h

@[simp] theorem equivOption_symm_none : (equivOption u).symm none = mk u.1 := rfl

@[simp] theorem equivOption_symm_some (a : DefinedValues α) :
    (equivOption u).symm (some a) = mk a.1 := rfl

/-- The equivalence does not depend on the chosen undefined value. -/
theorem equivOption_eq (u v : UndefinedValues α) : equivOption u = equivOption v :=
  Equiv.ext fun _ => rfl

end Option

@[simp] theorem equivOfAllDefined_mk (h : AllDefined α) (a : α) :
    equivOfAllDefined h (mk a) = ⟨a, h a⟩ := rfl

/-! ## Agreement with a supplied relation -/

@[simp] theorem toQuotient_mk (s : Setoid α) (h : UndefinedRelated s.r) (a : α) :
    toQuotient s h (mk a) = Quotient.mk s a := rfl

theorem toQuotient_surjective (s : Setoid α) (h : UndefinedRelated s.r) :
    Function.Surjective (toQuotient s h) := fun q =>
  Quotient.inductionOn q fun a => ⟨mk a, rfl⟩

/-- The quotient by a setoid relating all undefined values is the collapse, up to `toQuotient`,
exactly when it separates the defined values and crosses no strata. Otherwise it identifies
some defined values further. -/
theorem toQuotient_injective_iff (s : Setoid α) (h : UndefinedRelated s.r) :
    Function.Injective (toQuotient s h) ↔ SeparatesDefined s.r ∧ NoCrossStratum s.r :=
  Proofs.Prelude.Definedness.Collapse.toQuotient_injective_iff s h

end Collapse

/-- A reflexive relation is the collapse relation iff it relates all undefined values,
separates the defined values and relates no defined value to an undefined one. -/
theorem forall_iff_collapseRel_iff {r : α → α → Prop} (hr : ∀ x, r x x) :
    (∀ x y, r x y ↔ CollapseRel x y) ↔
      UndefinedRelated r ∧ SeparatesDefined r ∧ NoCrossStratum r :=
  Proofs.Prelude.Definedness.Collapse.forall_iff_collapseRel_iff hr

/-- A supplied setoid is the collapse setoid iff the same three conditions hold. -/
theorem setoid_eq_collapseSetoid_iff (s : Setoid α) :
    s = collapseSetoid α ↔
      UndefinedRelated s.r ∧ SeparatesDefined s.r ∧ NoCrossStratum s.r :=
  (⟨fun h => h ▸ fun _ _ => Iff.rfl, fun h => Setoid.ext fun a b => h a b⟩ :
    s = collapseSetoid α ↔ ∀ x y, s x y ↔ CollapseRel x y).trans
    (forall_iff_collapseRel_iff s.iseqv.refl)

/-- In a preorder, mutual `≤` is the collapse iff undefined values are mutually `≤`,
mutual `≤` separates defined values, and no defined value is mutually `≤` with an undefined
one. -/
theorem antisymmRel_iff_collapseRel [Preorder α] :
    (∀ x y : α, AntisymmRel (· ≤ ·) x y ↔ CollapseRel x y) ↔
      UndefinedEquivalent α ∧ SeparatesDefined (AntisymmRel (α := α) (· ≤ ·)) ∧
        NoCrossStratum (AntisymmRel (α := α) (· ≤ ·)) := by
  rw [forall_iff_collapseRel_iff fun _ => AntisymmRel.refl _ _]
  exact and_congr_left' ⟨fun h x y hx hy => (h x y hx hy).1,
    fun h x y hx hy => ⟨h x y hx hy, h y x hy hx⟩⟩

/-- No crossing makes definedness invariant along the relation. -/
theorem NoCrossStratum.definednessRespects {r : α → α → Prop} (h : NoCrossStratum r) :
    DefinednessRespects r := fun x y hxy =>
  ⟨fun hx => not_not.1 fun hy => (h x y hx hy).1 hxy,
    fun hy => not_not.1 fun hx => (h y x hy hx).2 hxy⟩

end Silmaril
