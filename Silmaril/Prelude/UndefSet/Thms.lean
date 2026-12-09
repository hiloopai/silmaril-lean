module

public import Silmaril.Prelude.UndefSet.Defs
public import Silmaril.Prelude.NSet.Thms
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Bounds.Defs
import Silmaril.Proofs.Prelude.UndefSet

/-! # Value-level `undef` and top-tagged sets: facts

* **Constructors.** `.defined` is injective and never `.undef`; the ordinary full choice `full`
  differs from `undef` on every carrier, the empty one included, where `.defined ∅ = full`.
* **Embeddings.** `Undef α → UndefNSet α → UndefSet α` are injective, send ordinary to ordinary
  and the marker to the marker, and the second is an order embedding.
* **Order.** Inclusion on the ordinary branch, `undef = ⊤`, and nothing ordinary above `undef`.
* **Freeze.** `freeze` is a monotone retraction of `.defined` that sends `undef` to the full set.
  It is neither injective nor order-reflecting: `undef` and `full` freeze to the same set. The
  squares: `UndefNSet.freeze'` is the coercion of `UndefNSet.freeze` and also
  `UndefSet.freeze' ∘ UndefNSet.toUndefSet`, where `UndefSet.freeze'` is `UndefSet.freeze`;
  `freezeStrict` has the same underlying set.
* **Naturality.** `freeze` commutes with `map f` (image) for every value iff `f` is surjective:
  `undef` freezes to `univ` in the target but to `range f` through the source.
* **No meets.** On a carrier with two distinct elements, `UndefNSet` has no binary lower bound
  operation (`UndefNSet.no_inf`): two disjoint ordinary nonempty sets have no lower bound at all,
  since `undef` is above them and no admissible set is below both. `UndefNSet.inter?` is the
  partial meet: `undef` is neutral, ordinary pairs meet by `NSet'.inter?`, a result is the
  greatest lower bound, and `none` means exactly that no lower bound exists.

Longer proofs are in `Silmaril.Proofs.Prelude.UndefSet`.
-/

public section

namespace Silmaril

universe u v

variable {α : Type u} {β : Type v}

namespace Undef

@[simp] theorem toUndefNSet_defined (a : α) :
    (defined a).toUndefNSet = .defined (NSet'.singleton a) := rfl
@[simp] theorem toUndefNSet_undef : (undef : Undef α).toUndefNSet = .undef := rfl
@[simp] theorem toUndefSet_defined (a : α) : (defined a).toUndefSet = .defined {a} := rfl
@[simp] theorem toUndefSet_undef : (undef : Undef α).toUndefSet = .undef := rfl

/-- The composite embedding is `toUndefSet`. -/
@[simp] theorem toUndefNSet_toUndefSet (x : Undef α) :
    x.toUndefNSet.toUndefSet = x.toUndefSet := by
  cases x <;> rfl

theorem toUndefNSet_injective : Function.Injective (toUndefNSet : Undef α → UndefNSet α) :=
  Proofs.Prelude.UndefSet.undef_toUndefNSet_injective

theorem toUndefSet_injective : Function.Injective (toUndefSet : Undef α → UndefSet α) :=
  Proofs.Prelude.UndefSet.undef_toUndefSet_injective

@[simp] theorem map_defined (f : α → β) (a : α) : (defined a).map f = defined (f a) := rfl
@[simp] theorem map_undef (f : α → β) : (undef : Undef α).map f = undef := rfl

@[simp] theorem equivOption_defined (a : α) : equivOption (defined a) = some a := rfl
@[simp] theorem equivOption_undef : equivOption (undef : Undef α) = none := rfl

end Undef

namespace UndefSet

theorem defined_injective : Function.Injective (defined : Set α → UndefSet α) :=
  fun _ _ h => by injection h

@[simp] theorem defined_ne_undef (s : Set α) : defined s ≠ undef := nofun
@[simp] theorem undef_ne_defined (s : Set α) : undef ≠ defined s := nofun

@[simp] theorem defined_le_defined {s t : Set α} : defined s ≤ defined t ↔ s ⊆ t := Iff.rfl
@[simp] theorem le_undef (x : UndefSet α) : x ≤ undef := le_top
@[simp] theorem not_undef_le_defined (s : Set α) : ¬ undef ≤ defined s := nofun
@[simp] theorem top_eq_undef : (⊤ : UndefSet α) = undef := rfl

/-- The ordinary full choice is not the marker, on every carrier. -/
@[simp] theorem full_ne_undef : (full : UndefSet α) ≠ undef := nofun

/-- On an empty carrier the empty and the full ordinary sets coincide, and both differ from
`undef`. -/
theorem defined_empty_eq_full [IsEmpty α] : defined (∅ : Set α) = full :=
  congrArg defined (Set.univ_eq_empty_iff.mpr inferInstance).symm

@[simp] theorem freeze_defined (s : Set α) : (defined s).freeze = s := rfl
@[simp] theorem freeze_undef : (undef : UndefSet α).freeze = Set.univ := rfl
@[simp] theorem freeze_full : (full : UndefSet α).freeze = Set.univ := rfl

/-- `freeze` retracts `defined`. -/
theorem freeze_leftInverse : Function.LeftInverse UndefSet.freeze (defined : Set α → _) :=
  fun _ => rfl

theorem freeze_mono : Monotone (UndefSet.freeze : UndefSet α → Set α) :=
  Proofs.Prelude.UndefSet.undefSet_freeze_mono

/-- `freeze` forgets the marker: `undef` and `full` have the same image. -/
theorem freeze_not_injective : ¬ Function.Injective (UndefSet.freeze : UndefSet α → Set α) :=
  fun h => full_ne_undef (h rfl)

/-- `freeze` does not reflect the order: `undef` freezes below `full` but is not below it. -/
theorem freeze_not_reflect :
    (undef : UndefSet α).freeze ≤ (full : UndefSet α).freeze ∧ ¬ (undef : UndefSet α) ≤ full :=
  ⟨le_rfl, nofun⟩

/-- `freeze'` is `freeze`: unconditional, and `.defined ∅` stays `∅`. -/
theorem freeze'_eq_freeze (x : UndefSet α) : x.freeze' = x.freeze := rfl
@[simp] theorem freeze'_defined (s : Set α) : (defined s).freeze' = s := rfl
@[simp] theorem freeze'_undef : (undef : UndefSet α).freeze' = Set.univ := rfl

@[simp] theorem map_defined (f : α → β) (s : Set α) : (defined s).map f = defined (f '' s) := rfl
@[simp] theorem map_undef (f : α → β) : (undef : UndefSet α).map f = undef := rfl

/-- On a surjection, `freeze` commutes with `map`. -/
theorem freeze_map_of_surjective {f : α → β} (hf : Function.Surjective f) (x : UndefSet α) :
    (x.map f).freeze = f '' x.freeze :=
  Proofs.Prelude.UndefSet.undefSet_freeze_map_of_surjective hf x

/-- `freeze` commutes with `map f` for every value exactly when `f` is surjective. -/
theorem freeze_map_iff (f : α → β) :
    (∀ x : UndefSet α, (x.map f).freeze = f '' x.freeze) ↔ Function.Surjective f :=
  Proofs.Prelude.UndefSet.undefSet_freeze_map_iff f

@[simp] theorem orderIsoWithTop_defined (s : Set α) :
    orderIsoWithTop (defined s) = (s : WithTop (Set α)) := rfl
@[simp] theorem orderIsoWithTop_undef : orderIsoWithTop (undef : UndefSet α) = ⊤ := rfl

end UndefSet

namespace UndefNSet

theorem defined_injective : Function.Injective (defined : NSet' α → UndefNSet α) :=
  fun _ _ h => by injection h

@[simp] theorem defined_ne_undef (s : NSet' α) : defined s ≠ undef := nofun
@[simp] theorem undef_ne_defined (s : NSet' α) : undef ≠ defined s := nofun

@[simp] theorem defined_le_defined {s t : NSet' α} : defined s ≤ defined t ↔ s ≤ t := Iff.rfl
@[simp] theorem le_undef (x : UndefNSet α) : x ≤ undef := le_top
@[simp] theorem not_undef_le_defined (s : NSet' α) : ¬ undef ≤ defined s := nofun
@[simp] theorem top_eq_undef : (⊤ : UndefNSet α) = undef := rfl

/-- The ordinary full choice is not the marker, on every carrier. -/
@[simp] theorem full_ne_undef : (full : UndefNSet α) ≠ undef := nofun

/-- On an empty carrier the ordinary branch has one value, `full`; the marker is a second one. -/
theorem eq_full_or_eq_undef [IsEmpty α] (x : UndefNSet α) : x = full ∨ x = undef := by
  cases x
  · exact .inl (congrArg defined (NSet'.eq_univ_of_isEmpty _))
  · exact .inr rfl

@[simp] theorem toUndefSet_defined (s : NSet' α) : (defined s).toUndefSet = .defined s := rfl
@[simp] theorem toUndefSet_undef : (undef : UndefNSet α).toUndefSet = .undef := rfl
@[simp] theorem toUndefSet_full : (full : UndefNSet α).toUndefSet = .full := rfl

theorem toUndefSet_injective : Function.Injective (toUndefSet : UndefNSet α → UndefSet α) :=
  Proofs.Prelude.UndefSet.toUndefSet_injective

/-- Forgetting admissibility is an order embedding. -/
@[simp] theorem toUndefSet_le_toUndefSet {x y : UndefNSet α} :
    x.toUndefSet ≤ y.toUndefSet ↔ x ≤ y :=
  Proofs.Prelude.UndefSet.toUndefSet_le_toUndefSet

@[simp] theorem freeze_defined (s : NSet' α) : (defined s).freeze = s := rfl
@[simp] theorem freeze_undef : (undef : UndefNSet α).freeze = NSet'.univ := rfl
@[simp] theorem freeze_full : (full : UndefNSet α).freeze = NSet'.univ := rfl

/-- `freeze` retracts `defined`, on every carrier. -/
theorem freeze_leftInverse : Function.LeftInverse UndefNSet.freeze (defined : NSet' α → _) :=
  fun _ => rfl

theorem freeze_mono : Monotone (UndefNSet.freeze : UndefNSet α → NSet' α) :=
  Proofs.Prelude.UndefSet.undefNSet_freeze_mono

/-- `freeze` forgets the marker: `undef` and `full` have the same image. -/
theorem freeze_not_injective : ¬ Function.Injective (UndefNSet.freeze : UndefNSet α → NSet' α) :=
  fun h => full_ne_undef (h rfl)

/-- `freeze` does not reflect the order. -/
theorem freeze_not_reflect :
    (undef : UndefNSet α).freeze ≤ (full : UndefNSet α).freeze ∧
      ¬ (undef : UndefNSet α) ≤ full :=
  ⟨le_rfl, nofun⟩

/-- `freeze'` is the underlying set of `freeze`. -/
theorem freeze'_eq_coe_freeze (x : UndefNSet α) : x.freeze' = (x.freeze : Set α) := rfl

/-- The forget/freeze square: freezing into a plain set is forgetting admissibility, then
freezing there. -/
theorem freeze'_eq_freeze_toUndefSet (x : UndefNSet α) : x.freeze' = x.toUndefSet.freeze := by
  cases x <;> rfl

/-- The same square, with `UndefSet.freeze'` spelled uniformly. -/
theorem freeze'_eq_freeze'_toUndefSet (x : UndefNSet α) : x.freeze' = x.toUndefSet.freeze' :=
  freeze'_eq_freeze_toUndefSet x

@[simp] theorem freeze'_defined (s : NSet' α) : (defined s).freeze' = s := rfl
@[simp] theorem freeze'_undef : (undef : UndefNSet α).freeze' = Set.univ := rfl

/-- The strict freeze has the same underlying set as `freeze'`. -/
@[simp] theorem coe_freezeStrict [Nonempty α] (x : UndefNSet α) :
    (x.freezeStrict : Set α) = x.freeze' := rfl

theorem freezeStrict_eq [Nonempty α] (x : UndefNSet α) :
    x.freezeStrict = NSet'.orderIsoNSet x.freeze := rfl

@[simp] theorem freezeStrict_defined [Nonempty α] (s : NSet' α) :
    (defined s).freezeStrict = s.toNSet := rfl
@[simp] theorem freezeStrict_undef [Nonempty α] :
    (undef : UndefNSet α).freezeStrict = NSet.univ := rfl

theorem freezeStrict_mono [Nonempty α] :
    Monotone (UndefNSet.freezeStrict : UndefNSet α → NSet α) :=
  fun _ _ h => freeze_mono h

/-- The value-level square: freezing an embedded value gives its singleton, or `univ` for the
marker. -/
theorem freeze_toUndefNSet (x : Undef α) :
    x.toUndefNSet.freeze' = match x with
      | .defined a => {a}
      | .undef => Set.univ := by
  cases x <;> rfl

@[simp] theorem map_defined (f : α → β) (hf) (s : NSet' α) :
    (defined s).map f hf = defined (s.image f hf) := rfl
@[simp] theorem map_undef (f : α → β) (hf) : (undef : UndefNSet α).map f hf = undef := rfl

/-- `map` commutes with forgetting admissibility. -/
theorem toUndefSet_map (f : α → β) (hf) (x : UndefNSet α) :
    (x.map f hf).toUndefSet = x.toUndefSet.map f := by
  cases x <;> rfl

/-- A surjection meets `map`'s premise. -/
theorem nonempty_of_surjective {f : α → β} (hf : Function.Surjective f) :
    Nonempty β → Nonempty α :=
  fun ⟨b⟩ => (hf b).elim fun a _ => ⟨a⟩

/-- On a surjection, `freeze'` commutes with `map`. -/
theorem freeze'_map_of_surjective {f : α → β} (hf : Function.Surjective f) (x : UndefNSet α) :
    (x.map f (nonempty_of_surjective hf)).freeze' = f '' x.freeze' := by
  rw [freeze'_eq_freeze_toUndefSet, toUndefSet_map, UndefSet.freeze_map_of_surjective hf,
    ← freeze'_eq_freeze_toUndefSet]

@[simp] theorem orderIsoWithTop_defined (s : NSet' α) :
    orderIsoWithTop (defined s) = (s : WithTop (NSet' α)) := rfl
@[simp] theorem orderIsoWithTop_undef : orderIsoWithTop (undef : UndefNSet α) = ⊤ := rfl

/-- Disjoint ordinary sets, one of them nonempty, have no lower bound: not `undef`, which is
above them, and no admissible set. -/
theorem not_exists_lowerBound {s t : NSet' α} (hs : (s : Set α).Nonempty)
    (hd : Disjoint (s : Set α) t) :
    ¬ ∃ z : UndefNSet α, z ≤ defined s ∧ z ≤ defined t :=
  Proofs.Prelude.UndefSet.not_exists_lowerBound hs hd

/-- On a carrier with two distinct elements, no binary operation is below both arguments. -/
theorem no_inf [Nontrivial α] :
    ¬ ∃ m : UndefNSet α → UndefNSet α → UndefNSet α, ∀ x y, m x y ≤ x ∧ m x y ≤ y :=
  Proofs.Prelude.UndefSet.no_inf

@[simp] theorem undef_inter? (y : UndefNSet α) : undef.inter? y = some y := rfl
@[simp] theorem defined_inter?_undef (s : NSet' α) :
    (defined s).inter? undef = some (defined s) := rfl
/-- `undef` is neutral on both sides. -/
theorem inter?_undef (x : UndefNSet α) : x.inter? undef = some x := by
  cases x <;> rfl
@[simp] theorem defined_inter?_defined (s t : NSet' α) :
    (defined s).inter? (defined t) = (s.inter? t).map defined := rfl

/-- A result of `inter?` is the greatest lower bound of the pair. -/
theorem isGLB_of_inter?_eq_some {x y z : UndefNSet α} (h : x.inter? y = some z) :
    IsGLB {x, y} z :=
  Proofs.Prelude.UndefSet.inter?_isGLB h

/-- `inter?` is `none` exactly when the pair has no lower bound. -/
theorem inter?_eq_none_iff {x y : UndefNSet α} :
    x.inter? y = none ↔ ¬ ∃ z, z ≤ x ∧ z ≤ y :=
  Proofs.Prelude.UndefSet.inter?_eq_none_iff

/-- `inter?` never invents the marker: its result is `undef` only when both operands are. -/
theorem inter?_eq_some_undef_iff {x y : UndefNSet α} :
    x.inter? y = some undef ↔ x = undef ∧ y = undef := by
  rcases x with s | _ <;> rcases y with t | _ <;> simp

/-- Hence no meet-semilattice (and no lattice) has this order. -/
theorem no_semilatticeInf [Nontrivial α] (L : SemilatticeInf (UndefNSet α))
    (h : ∀ x y : UndefNSet α, L.le x y ↔ x ≤ y) : False :=
  no_inf ⟨L.inf, fun x y =>
    ⟨(h _ _).mp (L.inf_le_left x y), (h _ _).mp (L.inf_le_right x y)⟩⟩

end UndefNSet

end Silmaril
