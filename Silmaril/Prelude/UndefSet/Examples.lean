module

public import Silmaril.Prelude.UndefSet.Thms

/-! # Examples: empty and finite carriers, lost invariants, missing meets

Small checks of the boundary cases of `Silmaril.Prelude.NSet` and `Silmaril.Prelude.UndefSet`.
-/

public section

namespace Silmaril.UndefSetExamples

open Silmaril

/-! ## The empty carrier -/

/-- No nonempty set of an empty type. -/
example : IsEmpty (NSet Empty) := inferInstance

/-- One admissible set of an empty type: `∅`, which is also the full set. -/
example : Unique (NSet' Empty) := inferInstance
example : (NSet'.empty : NSet' Empty) = NSet'.univ := NSet'.empty_eq_univ
example : ((NSet'.univ : NSet' Empty) : Set Empty) = ∅ := Set.univ_eq_empty_iff.mpr inferInstance

/-- Plain sets: `∅ = univ` on an empty carrier, yet the marker stays distinct. -/
example : UndefSet.defined (∅ : Set Empty) = UndefSet.full := UndefSet.defined_empty_eq_full
example : UndefSet.defined (∅ : Set Empty) ≠ UndefSet.undef := nofun

/-- `UndefNSet Empty` has exactly two values: the ordinary full choice and the marker. -/
example (x : UndefNSet Empty) : x = .full ∨ x = .undef := UndefNSet.eq_full_or_eq_undef x
example : (UndefNSet.full : UndefNSet Empty) ≠ .undef := UndefNSet.full_ne_undef

/-- Freezing on the empty carrier is unconditional and lands in the unique admissible set. -/
example : (UndefNSet.undef : UndefNSet Empty).freeze' = ∅ :=
  Set.univ_eq_empty_iff.mpr inferInstance

/-! ## Finite carriers and the strict bridge -/

/-- On `Bool` the strict freeze is available and agrees with `freeze'`. -/
example : ((UndefNSet.undef : UndefNSet Bool).freezeStrict : Set Bool) = Set.univ := rfl
example : (UndefNSet.defined (NSet'.singleton true)).freezeStrict = NSet.singleton true := rfl

/-- The strict bridge on `Fin (n + 1)`. -/
example (n : Nat) (x : UndefNSet (Fin (n + 1))) : (x.freezeStrict : Set _) = x.freeze' := rfl

/-- Admissible and nonempty sets agree on a nonempty finite carrier. -/
example : NSet' (Fin 3) ≃o NSet (Fin 3) := NSet'.orderIsoNSet

/-! ## Invariants an operation would lose -/

/-- The image of the only admissible set of `Empty` into `Unit` is empty: not admissible, so
`NSet'.image` needs `Nonempty Unit → Nonempty Empty`, which fails. -/
example :
    ¬ (Nonempty Unit → ((Empty.elim : Empty → Unit) '' (NSet'.univ : NSet' Empty)).Nonempty) :=
  fun h => (h ⟨()⟩).elim fun _ ⟨e, _⟩ => e.elim

/-- An empty index loses the invariant of an indexed union on a nonempty carrier. -/
example (f : Empty → NSet' Bool) : ¬ (Nonempty Bool → (⋃ i, (f i : Set Bool)).Nonempty) := by
  rw [NSet'.iUnion_admissible_iff]
  exact fun h => (h ⟨true⟩).elim fun e => e.elim

/-- `freeze` does not commute with `map` along a non-surjection: through the source, `undef`
freezes to `{true}`, in the target to `univ`. -/
example :
    ((UndefSet.undef : UndefSet Bool).map (fun _ => true)).freeze ≠
      (fun _ => true) '' (UndefSet.undef : UndefSet Bool).freeze := by
  intro h
  have : false ∈ (fun _ : Bool => true) '' (Set.univ : Set Bool) := h ▸ Set.mem_univ false
  simp at this

/-- `freeze` neither injects nor reflects the order, already on `Unit`. -/
example : (UndefSet.undef : UndefSet Unit).freeze = UndefSet.full.freeze ∧
    (UndefSet.undef : UndefSet Unit) ≠ .full := ⟨rfl, nofun⟩

/-! ## No meet in the top-tagged order -/

/-- `{true}` and `{false}` have no lower bound in `UndefNSet Bool`. -/
example : ¬ ∃ z : UndefNSet Bool,
    z ≤ .defined (NSet'.singleton true) ∧ z ≤ .defined (NSet'.singleton false) :=
  UndefNSet.not_exists_lowerBound (Set.singleton_nonempty _) (by simp)

/-- The partial intersection reports the missing meet as outer absence. -/
example : (NSet'.singleton true).inter? (NSet'.singleton false) = none :=
  NSet'.inter?_eq_none_iff.mpr ⟨⟨true⟩, by simp⟩

/-- When the intersection is admissible, `inter?` returns it. -/
example : (NSet'.univ : NSet' Bool).inter? (NSet'.singleton true) = some (NSet'.singleton true) :=
  NSet'.inter?_eq_some_iff.mpr (by simp)

/-! ## The partial meet on the top-tagged variant -/

/-- `undef` is neutral: with `full` it gives `full`, and two markers give the marker. -/
example : (UndefNSet.undef : UndefNSet Bool).inter? .full = some .full := rfl
example : (UndefNSet.full : UndefNSet Bool).inter? .undef = some .full := rfl
example : (UndefNSet.undef : UndefNSet Bool).inter? .undef = some .undef := rfl

/-- A disjoint ordinary pair has no meet: `none`, not `undef`. -/
example : (UndefNSet.defined (NSet'.singleton true)).inter? (.defined (NSet'.singleton false)) =
    none := by
  simp only [UndefNSet.defined_inter?_defined, Option.map_eq_none_iff]
  exact NSet'.inter?_eq_none_iff.mpr ⟨⟨true⟩, by simp⟩

/-- ... which is exactly the absence of a lower bound. -/
example : ¬ ∃ z : UndefNSet Bool,
    z ≤ .defined (NSet'.singleton true) ∧ z ≤ .defined (NSet'.singleton false) :=
  UndefNSet.inter?_eq_none_iff.mp (by
    simp only [UndefNSet.defined_inter?_defined, Option.map_eq_none_iff]
    exact NSet'.inter?_eq_none_iff.mpr ⟨⟨true⟩, by simp⟩)

/-- An overlapping ordinary pair meets in its intersection. -/
example : (UndefNSet.full : UndefNSet Bool).inter? (.defined (NSet'.singleton true)) =
    some (.defined (NSet'.singleton true)) := by
  change Option.map _ ((NSet'.univ : NSet' Bool).inter? (NSet'.singleton true)) = _
  rw [(NSet'.inter?_eq_some_iff (u := NSet'.singleton true)).mpr (by simp)]
  rfl

/-- On an empty carrier every ordinary pair meets (in `full = ∅`): `inter?` is never `none`. -/
example (x y : UndefNSet Empty) : x.inter? y ≠ none := by
  rw [Ne, UndefNSet.inter?_eq_none_iff, not_not]
  rcases UndefNSet.eq_full_or_eq_undef x with rfl | rfl <;>
    rcases UndefNSet.eq_full_or_eq_undef y with rfl | rfl <;>
    exact ⟨.full, by first | exact le_rfl | exact UndefNSet.le_undef _,
      by first | exact le_rfl | exact UndefNSet.le_undef _⟩

/-! ## More exact premises -/

/-- `UndefSet.freeze'` keeps the ordinary empty set, unlike the marker. -/
example : (UndefSet.defined (∅ : Set Bool)).freeze' = ∅ := rfl
example : (UndefSet.undef : UndefSet Bool).freeze' = Set.univ := rfl

/-- With the premise met (`Nonempty Unit → Nonempty Bool`), the image is admissible. -/
example : ((NSet'.univ : NSet' Bool).image (fun _ => ()) fun _ => ⟨true⟩ : Set Unit) = {()} := by
  ext; simp

/-- A nonempty index suffices for `NSet.iUnion`, and is needed: an empty family has empty union. -/
example (f : Empty → NSet Bool) : ¬ (⋃ i, (f i : Set Bool)).Nonempty := by
  rw [NSet.iUnion_nonempty_iff]; exact fun ⟨e⟩ => e.elim

/-- A preimage along a non-surjection may be empty: `preimageOf` needs its premise. -/
example : (fun _ : Bool => true) ⁻¹' ({false} : Set Bool) = ∅ := by ext; simp

end Silmaril.UndefSetExamples
