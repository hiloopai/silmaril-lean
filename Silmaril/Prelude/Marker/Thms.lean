module

public import Silmaril.Prelude.Marker.Defs
public import Mathlib.Logic.Equiv.Defs

/-! # Facts about `Poison` and `Uninit`

For each carrier:

* **Constructors.** `defined` is injective and never the marker.
* **Elimination.** `elim` on each constructor; `elim marker defined` is the identity.
* **Map.** `map` on each constructor, `map id = id` and `map (g ∘ f) = map g ∘ map f`.
* **Shape.** `equivOption` and `equivUndef` send `map f` to `Option.map f` and `Undef.map f`, so
  any further `Option` or `Undef` law about maps transfers through them.

* **Recognition.** `HasPoison.isPoison_poison` and `HasUninit.isUninit_uninit` for any instance;
  on the nominal carriers `Poison.isPoison_iff`, `Poison.not_isPoison_defined`,
  `Poison.hasPoison_poison` and the `Uninit` counterparts.

Nothing here relates a marker to definedness, an order or execution UB.
-/

@[expose] public section

namespace Silmaril

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w}

theorem HasPoison.isPoison_poison [RecognizesPoison α] [HasPoison α] :
    IsPoison (HasPoison.poison : α) :=
  HasPoison.poison_isPoison

theorem HasUninit.isUninit_uninit [RecognizesUninit α] [HasUninit α] :
    IsUninit (HasUninit.uninit : α) :=
  HasUninit.uninit_isUninit

namespace Poison

@[simp] theorem isPoison_iff {x : Poison α} : IsPoison x ↔ x = poison := Iff.rfl
@[simp] theorem hasPoison_poison : (HasPoison.poison : Poison α) = poison := rfl
theorem isPoison_poison : IsPoison (poison : Poison α) := rfl
theorem not_isPoison_defined (a : α) : ¬ IsPoison (defined a) := nofun

theorem defined_injective : Function.Injective (defined : α → Poison α) :=
  fun _ _ h => Poison.defined.inj h

@[simp] theorem defined_inj {a b : α} : defined a = defined b ↔ a = b :=
  defined_injective.eq_iff

@[simp] theorem defined_ne_poison (a : α) : defined a ≠ poison := nofun
@[simp] theorem poison_ne_defined (a : α) : poison ≠ defined a := nofun

@[simp] theorem elim_defined (p : γ) (f : α → γ) (a : α) : (defined a).elim p f = f a := rfl
@[simp] theorem elim_poison (p : γ) (f : α → γ) : (poison : Poison α).elim p f = p := rfl

@[simp] theorem elim_self (x : Poison α) : x.elim poison defined = x := by cases x <;> rfl

@[simp] theorem map_defined (f : α → β) (a : α) : (defined a).map f = defined (f a) := rfl
@[simp] theorem map_poison (f : α → β) : (poison : Poison α).map f = poison := rfl

@[simp] theorem map_id' (x : Poison α) : x.map id = x := by cases x <;> rfl
theorem map_id : map (id : α → α) = id := funext map_id'

@[simp] theorem map_map (g : β → γ) (f : α → β) (x : Poison α) :
    (x.map f).map g = x.map (g ∘ f) := by cases x <;> rfl
theorem map_comp (g : β → γ) (f : α → β) : map (g ∘ f) = map g ∘ map f :=
  funext fun x => (map_map g f x).symm

@[simp] theorem map_eq_poison_iff {f : α → β} {x : Poison α} : x.map f = poison ↔ x = poison := by
  cases x <;> simp

@[simp] theorem equivOption_defined (a : α) : equivOption (defined a) = some a := rfl
@[simp] theorem equivOption_poison : equivOption (poison : Poison α) = none := rfl

theorem equivOption_map (f : α → β) (x : Poison α) :
    equivOption (x.map f) = (equivOption x).map f := by cases x <;> rfl

@[simp] theorem equivUndef_defined (a : α) : equivUndef (defined a) = .defined a := rfl
@[simp] theorem equivUndef_poison : equivUndef (poison : Poison α) = .undef := rfl

theorem equivUndef_map (f : α → β) (x : Poison α) :
    equivUndef (x.map f) = (equivUndef x).map f := by cases x <;> rfl

end Poison

namespace Uninit

@[simp] theorem isUninit_iff {x : Uninit α} : IsUninit x ↔ x = uninit := Iff.rfl
@[simp] theorem hasUninit_uninit : (HasUninit.uninit : Uninit α) = uninit := rfl
theorem isUninit_uninit : IsUninit (uninit : Uninit α) := rfl
theorem not_isUninit_defined (a : α) : ¬ IsUninit (defined a) := nofun

theorem defined_injective : Function.Injective (defined : α → Uninit α) :=
  fun _ _ h => Uninit.defined.inj h

@[simp] theorem defined_inj {a b : α} : defined a = defined b ↔ a = b :=
  defined_injective.eq_iff

@[simp] theorem defined_ne_uninit (a : α) : defined a ≠ uninit := nofun
@[simp] theorem uninit_ne_defined (a : α) : uninit ≠ defined a := nofun

@[simp] theorem elim_defined (u : γ) (f : α → γ) (a : α) : (defined a).elim u f = f a := rfl
@[simp] theorem elim_uninit (u : γ) (f : α → γ) : (uninit : Uninit α).elim u f = u := rfl

@[simp] theorem elim_self (x : Uninit α) : x.elim uninit defined = x := by cases x <;> rfl

@[simp] theorem map_defined (f : α → β) (a : α) : (defined a).map f = defined (f a) := rfl
@[simp] theorem map_uninit (f : α → β) : (uninit : Uninit α).map f = uninit := rfl

@[simp] theorem map_id' (x : Uninit α) : x.map id = x := by cases x <;> rfl
theorem map_id : map (id : α → α) = id := funext map_id'

@[simp] theorem map_map (g : β → γ) (f : α → β) (x : Uninit α) :
    (x.map f).map g = x.map (g ∘ f) := by cases x <;> rfl
theorem map_comp (g : β → γ) (f : α → β) : map (g ∘ f) = map g ∘ map f :=
  funext fun x => (map_map g f x).symm

@[simp] theorem map_eq_uninit_iff {f : α → β} {x : Uninit α} : x.map f = uninit ↔ x = uninit := by
  cases x <;> simp

@[simp] theorem equivOption_defined (a : α) : equivOption (defined a) = some a := rfl
@[simp] theorem equivOption_uninit : equivOption (uninit : Uninit α) = none := rfl

theorem equivOption_map (f : α → β) (x : Uninit α) :
    equivOption (x.map f) = (equivOption x).map f := by cases x <;> rfl

@[simp] theorem equivUndef_defined (a : α) : equivUndef (defined a) = .defined a := rfl
@[simp] theorem equivUndef_uninit : equivUndef (uninit : Uninit α) = .undef := rfl

theorem equivUndef_map (f : α → β) (x : Uninit α) :
    equivUndef (x.map f) = (equivUndef x).map f := by cases x <;> rfl

end Uninit

end Silmaril
