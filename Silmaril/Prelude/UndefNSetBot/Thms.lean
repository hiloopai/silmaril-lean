module

public import Silmaril.Prelude.UndefNSetBot.Defs
public import Silmaril.Prelude.NSet.Thms
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Hom.Basic
import Silmaril.Proofs.Prelude.UndefNSetBot

/-! # Bottom-tagged admissible sets: the lattice and its facts

* **Lattice.** `UndefNSetBot α` is a distributive lattice with `⊥ = undef` and `⊤ = full`, on
  every carrier (no `Nonempty α`). `⊔` is union on ordinary sets with `undef` as unit; `⊓` is
  the foundation's partial `NSet'.inter?` with `none` completed to `undef`
  (`inf_defined`, `inf_defined_eq_defined_iff`, `inf_defined_eq_undef_iff`).
* **Inhabited carrier.** `orderIsoSet : UndefNSetBot α ≃o Set α` sends exactly `undef` to `∅`
  (`toSet_eq_empty_iff`); `toSet` turns `⊔` into `∪` and `⊓` into `∩`.
* **Empty carrier.** Two points, `undef < full`, with `.defined ∅ = full`
  (`defined_empty_eq_full`), as the chain `false < true` (`orderIsoBool`). Not isomorphic to
  `Set α`, which has one point there (`not_nonempty_equiv_set`); `toSet` collapses both points.
* **Freeze.** `freeze` fixes ordinary sets and sends `undef` to `NSet'.univ`. It is monotone on
  ordinary sets, but monotone overall exactly on a subsingleton carrier
  (`freeze_monotone_iff`): with two values `a ≠ b`, `undef ≤ {a}` but `univ ⊄ {a}`.

Longer proofs are in `Silmaril.Proofs.Prelude.UndefNSetBot`.
-/

@[expose] public section

namespace Silmaril

universe u v

variable {α : Type u} {β : Type v}

namespace UndefNSetBot

/-! ## The lattice laws of the raw operations

Stated on `UndefNSetBot.sup` and `UndefNSetBot.inf` before they are bundled. -/

protected theorem le_sup_left' (x y : UndefNSetBot α) : x ≤ x.sup y :=
  Proofs.Prelude.UndefNSetBot.le_sup_left x y
protected theorem le_sup_right' (x y : UndefNSetBot α) : y ≤ x.sup y :=
  Proofs.Prelude.UndefNSetBot.le_sup_right x y
protected theorem sup_le' {x y z : UndefNSetBot α} (h₁ : x ≤ z) (h₂ : y ≤ z) : x.sup y ≤ z :=
  Proofs.Prelude.UndefNSetBot.sup_le h₁ h₂
protected theorem inf_le_left' (x y : UndefNSetBot α) : x.inf y ≤ x :=
  Proofs.Prelude.UndefNSetBot.inf_le_left x y
protected theorem inf_le_right' (x y : UndefNSetBot α) : x.inf y ≤ y :=
  Proofs.Prelude.UndefNSetBot.inf_le_right x y
protected theorem le_inf' {x y z : UndefNSetBot α} (h₁ : x ≤ y) (h₂ : x ≤ z) : x ≤ y.inf z :=
  Proofs.Prelude.UndefNSetBot.le_inf h₁ h₂
protected theorem le_sup_inf' (x y z : UndefNSetBot α) :
    (x.sup y).inf (x.sup z) ≤ x.sup (y.inf z) :=
  Proofs.Prelude.UndefNSetBot.le_sup_inf x y z

/-- The distributive lattice of choices, on every carrier. `⊔` is `UndefNSetBot.sup`, `⊓` is
`UndefNSetBot.inf`. -/
noncomputable instance : DistribLattice (UndefNSetBot α) where
  sup := UndefNSetBot.sup
  le_sup_left := UndefNSetBot.le_sup_left'
  le_sup_right := UndefNSetBot.le_sup_right'
  sup_le _ _ _ := UndefNSetBot.sup_le'
  inf := UndefNSetBot.inf
  inf_le_left := UndefNSetBot.inf_le_left'
  inf_le_right := UndefNSetBot.inf_le_right'
  le_inf _ _ _ := UndefNSetBot.le_inf'
  le_sup_inf := UndefNSetBot.le_sup_inf'

/-! ## Constructors and order -/

theorem defined_injective : Function.Injective (defined : NSet' α → UndefNSetBot α) :=
  fun _ _ h => by injection h

@[simp] theorem defined_inj {s t : NSet' α} : defined s = defined t ↔ s = t :=
  defined_injective.eq_iff
@[simp] theorem defined_ne_undef (s : NSet' α) : defined s ≠ undef := nofun
@[simp] theorem undef_ne_defined (s : NSet' α) : undef ≠ defined s := nofun

@[simp] theorem defined_le_defined {s t : NSet' α} : defined s ≤ defined t ↔ s ≤ t := Iff.rfl
@[simp] theorem undef_le (x : UndefNSetBot α) : undef ≤ x := trivial
@[simp] theorem not_defined_le_undef (s : NSet' α) : ¬ defined s ≤ undef := nofun
@[simp] theorem bot_eq_undef : (⊥ : UndefNSetBot α) = undef := rfl
@[simp] theorem top_eq_full : (⊤ : UndefNSetBot α) = full := rfl

/-- `undef` is the bottom. -/
theorem isBot_undef : IsBot (undef : UndefNSetBot α) := undef_le

/-- The ordinary full choice is not the marker, on every carrier. -/
@[simp] theorem full_ne_undef : (full : UndefNSetBot α) ≠ undef := nofun

/-- The marker is strictly below the full choice, on every carrier. -/
theorem undef_lt_full : (undef : UndefNSetBot α) < full :=
  lt_of_le_of_ne trivial full_ne_undef.symm

/-! ## Join and meet -/

@[simp] theorem undef_sup (x : UndefNSetBot α) : undef ⊔ x = x := rfl
@[simp] theorem sup_undef (x : UndefNSetBot α) : x ⊔ undef = x := by cases x <;> rfl
@[simp] theorem defined_sup_defined (s t : NSet' α) :
    defined s ⊔ defined t = defined (s ⊔ t) := rfl

@[simp] theorem undef_inf (x : UndefNSetBot α) : undef ⊓ x = undef := rfl
@[simp] theorem inf_undef (x : UndefNSetBot α) : x ⊓ undef = undef := by cases x <;> rfl

/-- The meet of two ordinary sets is the partial intersection `NSet'.inter?`, with its `none`
read as the bottom. -/
theorem inf_defined (s t : NSet' α) :
    defined s ⊓ defined t = (s.inter? t).elim undef defined := rfl

/-- The meet of two ordinary sets is ordinary `u` exactly when `u` is their intersection. -/
theorem inf_defined_eq_defined_iff {s t u : NSet' α} :
    defined s ⊓ defined t = defined u ↔ (u : Set α) = (s : Set α) ∩ t :=
  Proofs.Prelude.UndefNSetBot.inf_defined_eq_defined_iff

/-- The meet of two ordinary sets is `undef` exactly when the carrier is inhabited and they are
disjoint: exactly where `NSet'.inter?` returns `none`. -/
theorem inf_defined_eq_undef_iff {s t : NSet' α} :
    defined s ⊓ defined t = undef ↔ Nonempty α ∧ (s : Set α) ∩ t = ∅ :=
  Proofs.Prelude.UndefNSetBot.inf_defined_eq_undef_iff

/-- An admissible intersection is the meet. -/
theorem inf_defined_of {s t : NSet' α} (h : Nonempty α → ((s : Set α) ∩ t).Nonempty) :
    defined s ⊓ defined t = defined (s.interOf t h) :=
  inf_defined_eq_defined_iff.mpr rfl

/-! ## The inhabited carrier: `Set α` -/

@[simp] theorem toSet_defined (s : NSet' α) : (defined s).toSet = s := rfl
@[simp] theorem toSet_undef : (undef : UndefNSetBot α).toSet = ∅ := rfl
@[simp] theorem toSet_full : (full : UndefNSetBot α).toSet = Set.univ := rfl

/-- `toSet` turns joins into unions, on every carrier. -/
@[simp] theorem toSet_sup (x y : UndefNSetBot α) : (x ⊔ y).toSet = x.toSet ∪ y.toSet :=
  Proofs.Prelude.UndefNSetBot.toSet_sup x y

/-- On an inhabited carrier, `toSet` turns meets into intersections. -/
@[simp] theorem toSet_inf [Nonempty α] (x y : UndefNSetBot α) :
    (x ⊓ y).toSet = x.toSet ∩ y.toSet :=
  Proofs.Prelude.UndefNSetBot.toSet_inf x y

/-- On an inhabited carrier, only the marker reads as the empty set. -/
@[simp] theorem toSet_eq_empty_iff [Nonempty α] {x : UndefNSetBot α} :
    x.toSet = ∅ ↔ x = undef :=
  Proofs.Prelude.UndefNSetBot.toSet_eq_empty_iff

/-- On an inhabited carrier, `toSet` reflects the order. -/
@[simp] theorem toSet_subset_toSet [Nonempty α] {x y : UndefNSetBot α} :
    x.toSet ⊆ y.toSet ↔ x ≤ y :=
  Proofs.Prelude.UndefNSetBot.toSet_le_toSet

theorem ofSet_toSet [Nonempty α] (x : UndefNSetBot α) : ofSet x.toSet = x :=
  Proofs.Prelude.UndefNSetBot.ofSet_toSet x
theorem toSet_ofSet [Nonempty α] (s : Set α) : (ofSet s).toSet = s :=
  Proofs.Prelude.UndefNSetBot.toSet_ofSet s

/-- On an inhabited carrier, `toSet` is an order isomorphism onto `Set α`, with inverse `ofSet`. -/
noncomputable def orderIsoSet [Nonempty α] : UndefNSetBot α ≃o Set α where
  toFun := toSet
  invFun := ofSet
  left_inv := ofSet_toSet
  right_inv := toSet_ofSet
  map_rel_iff' := toSet_subset_toSet

@[simp] theorem orderIsoSet_apply [Nonempty α] (x : UndefNSetBot α) :
    orderIsoSet x = x.toSet := rfl
@[simp] theorem orderIsoSet_symm_apply [Nonempty α] (s : Set α) :
    orderIsoSet.symm s = ofSet s := rfl

theorem ofSet_empty [Nonempty α] : ofSet (∅ : Set α) = undef :=
  orderIsoSet.symm_apply_eq.mpr rfl

theorem ofSet_of_nonempty [Nonempty α] {s : Set α} (h : s.Nonempty) :
    ofSet s = defined ⟨s, fun _ => h⟩ :=
  orderIsoSet.symm_apply_eq.mpr rfl

/-! ## The empty carrier: a two-point chain -/

/-- On an empty carrier there are two values: the marker and the ordinary full choice. -/
theorem eq_undef_or_eq_full [IsEmpty α] (x : UndefNSetBot α) : x = undef ∨ x = full :=
  Proofs.Prelude.UndefNSetBot.eq_undef_or_eq_full x

/-- On an empty carrier the ordinary empty set is the full choice, and stays above `undef`. -/
theorem defined_empty_eq_full [IsEmpty α] : defined (NSet'.empty : NSet' α) = full :=
  congrArg defined NSet'.empty_eq_univ

theorem undef_lt_defined_empty [IsEmpty α] : (undef : UndefNSetBot α) < defined NSet'.empty :=
  defined_empty_eq_full (α := α) ▸ undef_lt_full

@[simp] theorem toBool_defined (s : NSet' α) : (defined s).toBool = true := rfl
@[simp] theorem toBool_undef : (undef : UndefNSetBot α).toBool = false := rfl

theorem ofBool_toBool [IsEmpty α] (x : UndefNSetBot α) : ofBool x.toBool = x :=
  Proofs.Prelude.UndefNSetBot.ofBool_toBool x

/-- On an empty carrier, `toBool` reflects the order. -/
theorem toBool_le_toBool [IsEmpty α] {x y : UndefNSetBot α} : x.toBool ≤ y.toBool ↔ x ≤ y :=
  Proofs.Prelude.UndefNSetBot.toBool_le_toBool

/-- On an empty carrier, the order is the chain `false < true`. -/
def orderIsoBool [IsEmpty α] : UndefNSetBot α ≃o Bool where
  toFun := toBool
  invFun := ofBool
  left_inv := ofBool_toBool
  right_inv b := by cases b <;> rfl
  map_rel_iff' := toBool_le_toBool

@[simp] theorem orderIsoBool_apply [IsEmpty α] (x : UndefNSetBot α) :
    orderIsoBool x = x.toBool := rfl
@[simp] theorem orderIsoBool_symm_apply [IsEmpty α] (b : Bool) :
    (orderIsoBool (α := α)).symm b = ofBool b := rfl

/-- On an empty carrier, `toSet` collapses both points to `∅`: it is not injective. -/
theorem toSet_not_injective [IsEmpty α] :
    ¬ Function.Injective (toSet : UndefNSetBot α → Set α) :=
  fun h => full_ne_undef (h (Subsingleton.elim _ _))

/-- On an empty carrier, `UndefNSetBot α` has two points and `Set α` one: no bijection, so no
order isomorphism with the powerset. -/
theorem not_nonempty_equiv_set [IsEmpty α] : ¬ Nonempty (UndefNSetBot α ≃ Set α) :=
  fun ⟨e⟩ => full_ne_undef (e.injective (Subsingleton.elim _ _))

/-! ## Freeze -/

@[simp] theorem freeze_defined (s : NSet' α) : (defined s).freeze = s := rfl
@[simp] theorem freeze_undef : (undef : UndefNSetBot α).freeze = NSet'.univ := rfl
@[simp] theorem freeze_full : (full : UndefNSetBot α).freeze = NSet'.univ := rfl

/-- `freeze` retracts `defined`, on every carrier. -/
theorem freeze_leftInverse : Function.LeftInverse UndefNSetBot.freeze (defined : NSet' α → _) :=
  fun _ => rfl

/-- `freeze` forgets the marker: `undef` and `full` have the same image. -/
theorem freeze_not_injective :
    ¬ Function.Injective (UndefNSetBot.freeze : UndefNSetBot α → NSet' α) :=
  fun h => full_ne_undef (h rfl)

/-- `freeze` is monotone on the ordinary branch. -/
theorem freeze_monotoneOn :
    MonotoneOn (UndefNSetBot.freeze : UndefNSetBot α → NSet' α) {x | x ≠ undef} :=
  Proofs.Prelude.UndefNSetBot.freeze_monotoneOn

/-- With the marker at the bottom, freezing it to the full choice is monotone exactly when the
carrier has at most one value. -/
theorem freeze_monotone_iff :
    Monotone (UndefNSetBot.freeze : UndefNSetBot α → NSet' α) ↔ Subsingleton α :=
  Proofs.Prelude.UndefNSetBot.freeze_monotone_iff

/-- Two distinct values make the freeze non-monotone: `undef ≤ {a}` but `univ ⊄ {a}`. -/
theorem freeze_not_monotone [Nontrivial α] :
    ¬ Monotone (UndefNSetBot.freeze : UndefNSetBot α → NSet' α) :=
  fun h => not_subsingleton α (freeze_monotone_iff.mp h)

/-- `freeze'` is the underlying set of `freeze`. -/
theorem freeze'_eq_coe_freeze (x : UndefNSetBot α) : x.freeze' = (x.freeze : Set α) := rfl
@[simp] theorem freeze'_defined (s : NSet' α) : (defined s).freeze' = s := rfl
@[simp] theorem freeze'_undef : (undef : UndefNSetBot α).freeze' = Set.univ := rfl

/-- The reading `toSet` (marker as `∅`) is below the freeze (marker as `univ`). -/
theorem toSet_subset_freeze' (x : UndefNSetBot α) : x.toSet ⊆ x.freeze' := by
  cases x
  exacts [subset_rfl, Set.empty_subset _]

@[simp] theorem coe_freezeStrict [Nonempty α] (x : UndefNSetBot α) :
    (x.freezeStrict : Set α) = x.freeze' := rfl
@[simp] theorem freezeStrict_defined [Nonempty α] (s : NSet' α) :
    (defined s).freezeStrict = s.toNSet := rfl
@[simp] theorem freezeStrict_undef [Nonempty α] :
    (undef : UndefNSetBot α).freezeStrict = NSet.univ := rfl

/-! ## Map and `WithBot` -/

@[simp] theorem map_defined (f : α → β) (hf) (s : NSet' α) :
    (defined s).map f hf = defined (s.image f hf) := rfl
@[simp] theorem map_undef (f : α → β) (hf) : (undef : UndefNSetBot α).map f hf = undef := rfl

@[simp] theorem orderIsoWithBot_defined (s : NSet' α) :
    orderIsoWithBot (defined s) = (s : WithBot (NSet' α)) := rfl
@[simp] theorem orderIsoWithBot_undef : orderIsoWithBot (undef : UndefNSetBot α) = ⊥ := rfl

end UndefNSetBot

end Silmaril
