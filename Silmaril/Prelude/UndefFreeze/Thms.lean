module

public import Silmaril.Prelude.UndefFreeze.Defs
public import Silmaril.Prelude.Freeze.Thms
public import Silmaril.Prelude.UndefSet.Thms
public import Silmaril.Prelude.UndefNSetBot.Thms

/-! # Value-level `undef` in the generic vocabulary: laws

* **Strata.** On each tagged carrier, `IsDefined x ↔ x ≠ undef`, `IsUndefined x ↔ x = undef`,
  the generic marker is the constructor `.undef` (`hasUndef_eq`), and it is the only undefined
  value (`uniqueUndefined`). `NSet` and `NSet'` are all-defined.
* **Order.** In the top-tagged `UndefSet` and `UndefNSet`, `undef` is the top and above the
  defined stratum, never below it. In the bottom-tagged `UndefNSetBot`, `undef` is the bottom and
  below the defined stratum, never above it.
* **Freeze.** Each instance fixes defined values through the ordinary constructor
  (`fixesDefined`), sends `undef` to the full choice (`freezesUndefTo`), and is determined by
  these two laws (`freeze_instance_unique`). Into `NSet'` the results are defined
  (`resultDefined`), so freeze makes `undef` defined (`not_preservesUndefined`). Into bare
  `Set α`, which has no definedness, the counterpart is that re-including a frozen set gives a
  defined value (`isDefined_defined_freeze`). The top-tagged freezes are monotone; the
  bottom-tagged ones are monotone on the defined stratum only, and not monotone once `α` has two
  values (`UndefNSetBot.freeze_not_monotone'`, an instance of the generic
  `Freeze.le_freeze_of_belowDefined` constraint).
* **Embeddings.** `Undef.toUndefNSet`, `Undef.toUndefSet` and `UndefNSet.toUndefSet` preserve
  both strata; `UndefSet.defined ∅` is defined (it is not `undef`), on every carrier.
* **Top against bottom.** `UndefNSet.equivBot` preserves both strata and commutes with freeze,
  but is not monotone, and neither is its inverse. On ordinary pairs the foundation's partial
  `UndefNSet.inter?` succeeds exactly where the bottom-tagged `⊓` is ordinary, with the same
  result, and fails exactly where `⊓` is the marker; on the marker, `inter?` is neutral and `⊓`
  absorbing.
-/

public section

namespace Silmaril

universe u

variable {α : Type u}

open Freeze

namespace Undef

@[simp] theorem isDefined_defined (a : α) : IsDefined (defined a) := trivial
@[simp] theorem not_isDefined_undef : ¬ IsDefined (undef : Undef α) := id
@[simp] theorem hasUndef_eq : (HasUndef.undef : Undef α) = undef := rfl

theorem isDefined_iff {x : Undef α} : IsDefined x ↔ x ≠ undef := by
  cases x <;> simp

@[simp] theorem isUndefined_iff {x : Undef α} : IsUndefined x ↔ x = undef := by
  cases x <;> simp [IsUndefined]

theorem uniqueUndefined : UniqueUndefined (Undef α) :=
  fun _ _ ha hb => (isUndefined_iff.mp ha).trans (isUndefined_iff.mp hb).symm

/-- Embedding a value as a singleton preserves both strata. -/
theorem preservesDefinedness_toUndefNSet :
    PreservesDefinedness (toUndefNSet : Undef α → UndefNSet α) :=
  ⟨fun | defined _, _ => trivial, fun | defined _, h => absurd trivial h | undef, h => h⟩

/-- Embedding a value as a singleton plain set preserves both strata. -/
theorem preservesDefinedness_toUndefSet :
    PreservesDefinedness (toUndefSet : Undef α → UndefSet α) :=
  ⟨fun | defined _, _ => trivial, fun | defined _, h => absurd trivial h | undef, h => h⟩

end Undef

namespace UndefSet

@[simp] theorem isDefined_defined (s : Set α) : IsDefined (defined s) := trivial
@[simp] theorem not_isDefined_undef : ¬ IsDefined (undef : UndefSet α) := id
@[simp] theorem hasUndef_eq : (HasUndef.undef : UndefSet α) = undef := rfl

/-- The empty plain set is defined: an ordinary choice, not the marker. -/
theorem isDefined_defined_empty : IsDefined (defined (∅ : Set α)) := trivial

theorem isDefined_iff {x : UndefSet α} : IsDefined x ↔ x ≠ undef := by
  cases x <;> simp

@[simp] theorem isUndefined_iff {x : UndefSet α} : IsUndefined x ↔ x = undef := by
  cases x <;> simp [IsUndefined]

theorem uniqueUndefined : UniqueUndefined (UndefSet α) :=
  fun _ _ ha hb => (isUndefined_iff.mp ha).trans (isUndefined_iff.mp hb).symm

theorem isTop_undef : IsTop (undef : UndefSet α) := le_undef
theorem aboveDefined_undef : AboveDefined (undef : UndefSet α) := fun x _ => le_undef x
theorem not_belowDefined_undef : ¬ BelowDefined (undef : UndefSet α) :=
  fun h => not_undef_le_defined ∅ (h _ trivial)

@[simp] theorem freeze_eq (x : UndefSet α) : (freeze x : Set α) = x.freeze := rfl

/-- Every ordinary set, `∅` included, is a safe inclusion. -/
theorem safeInclusion : SafeInclusion (defined : Set α → UndefSet α) := fun _ => trivial

theorem fixesDefined : FixesDefined (Dst := Set α) (defined : Set α → UndefSet α)
  | defined _, _ => rfl

theorem freezesUndefTo : FreezesUndefTo (Src := UndefSet α) (Set.univ : Set α) := rfl

/-- Re-including a frozen set gives a defined value: `ResultDefined` for the target `Set α`,
which carries no definedness of its own. -/
theorem isDefined_defined_freeze (x : UndefSet α) : IsDefined (defined (freeze x : Set α)) :=
  trivial

theorem freeze_monotone : Monotone (freeze : UndefSet α → Set α) := freeze_mono

/-- Any freeze into `Set α` with these two laws is this instance. -/
theorem freeze_instance_unique (G : Freeze (UndefSet α) (Set α))
    (hP : FixesDefined (F := G) (defined : Set α → UndefSet α))
    (hc : FreezesUndefTo (F := G) (Set.univ : Set α)) : G = instFreezeSet :=
  ext_of_laws defined_injective uniqueUndefined hP fixesDefined hc freezesUndefTo

end UndefSet

namespace UndefNSet

@[simp] theorem isDefined_defined (s : NSet' α) : IsDefined (defined s) := trivial
@[simp] theorem not_isDefined_undef : ¬ IsDefined (undef : UndefNSet α) := id
@[simp] theorem hasUndef_eq : (HasUndef.undef : UndefNSet α) = undef := rfl

theorem isDefined_iff {x : UndefNSet α} : IsDefined x ↔ x ≠ undef := by
  cases x <;> simp

@[simp] theorem isUndefined_iff {x : UndefNSet α} : IsUndefined x ↔ x = undef := by
  cases x <;> simp [IsUndefined]

theorem uniqueUndefined : UniqueUndefined (UndefNSet α) :=
  fun _ _ ha hb => (isUndefined_iff.mp ha).trans (isUndefined_iff.mp hb).symm

theorem isTop_undef : IsTop (undef : UndefNSet α) := le_undef
theorem aboveDefined_undef : AboveDefined (undef : UndefNSet α) := fun x _ => le_undef x
theorem not_belowDefined_undef : ¬ BelowDefined (undef : UndefNSet α) :=
  fun h => not_undef_le_defined NSet'.univ (h _ trivial)

/-- Forgetting admissibility preserves both strata. -/
theorem preservesDefinedness_toUndefSet :
    PreservesDefinedness (toUndefSet : UndefNSet α → UndefSet α) :=
  ⟨fun | defined _, _ => trivial, fun | defined _, h => absurd trivial h | undef, h => h⟩

@[simp] theorem freeze_eq (x : UndefNSet α) : (freeze x : NSet' α) = x.freeze := rfl
@[simp] theorem freeze_eq' (x : UndefNSet α) : (freeze x : Set α) = x.freeze' := rfl

theorem safeInclusion : SafeInclusion (defined : NSet' α → UndefNSet α) := fun _ => trivial

theorem fixesDefined : FixesDefined (Dst := NSet' α) (defined : NSet' α → UndefNSet α)
  | defined _, _ => rfl

theorem freezesUndefTo : FreezesUndefTo (Src := UndefNSet α) (NSet'.univ : NSet' α) := rfl

theorem resultDefined : ResultDefined (Src := UndefNSet α) (Dst := NSet' α) := fun _ => trivial

theorem not_preservesUndefined : ¬ PreservesUndefined (freeze : UndefNSet α → NSet' α) :=
  resultDefined.not_preservesUndefined

/-- Into a plain set, a defined value comes back as the same plain set: the plain-set freeze
fixes defined values up to forgetting admissibility. -/
theorem defined_freeze_eq_toUndefSet {x : UndefNSet α} (hx : IsDefined x) :
    UndefSet.defined (freeze x : Set α) = x.toUndefSet := by
  cases x
  exacts [rfl, absurd hx id]

theorem freezesUndefTo' : FreezesUndefTo (Src := UndefNSet α) (Set.univ : Set α) := rfl

theorem isDefined_defined_freeze (x : UndefNSet α) : IsDefined (defined (freeze x : NSet' α)) :=
  trivial

theorem freeze_monotone : Monotone (freeze : UndefNSet α → NSet' α) := freeze_mono
theorem freeze_monotone' : Monotone (freeze : UndefNSet α → Set α) :=
  fun _ _ h => NSet'.le_iff.mp (freeze_mono h)

/-- The strict conversion fixes defined values through `NSet.toNSet'`. -/
theorem freezeStrict_fixesDefined [Nonempty α] {x : UndefNSet α} (hx : IsDefined x) :
    defined x.freezeStrict.toNSet' = x := by
  cases x
  exacts [rfl, absurd hx id]

theorem freeze_instance_unique (G : Freeze (UndefNSet α) (NSet' α))
    (hP : FixesDefined (F := G) (defined : NSet' α → UndefNSet α))
    (hc : FreezesUndefTo (F := G) (NSet'.univ : NSet' α)) : G = instFreezeNSet' :=
  ext_of_laws defined_injective uniqueUndefined hP fixesDefined hc freezesUndefTo

/-! ### Against the bottom-tagged order -/

@[simp] theorem equivBot_defined (s : NSet' α) : equivBot (defined s) = .defined s := rfl
@[simp] theorem equivBot_undef : equivBot (undef : UndefNSet α) = .undef := rfl
@[simp] theorem equivBot_symm_defined (s : NSet' α) :
    equivBot.symm (UndefNSetBot.defined s) = defined s := rfl
@[simp] theorem equivBot_symm_undef : equivBot.symm (UndefNSetBot.undef : UndefNSetBot α) = undef :=
  rfl

theorem preservesDefinedness_equivBot :
    PreservesDefinedness (equivBot : UndefNSet α → UndefNSetBot α) :=
  ⟨fun | defined _, _ => trivial, fun | defined _, h => absurd trivial h | undef, h => h⟩

theorem preservesDefinedness_equivBot_symm :
    PreservesDefinedness (equivBot.symm : UndefNSetBot α → UndefNSet α) :=
  ⟨fun | .defined _, _ => trivial, fun | .defined _, h => absurd trivial h | .undef, h => h⟩

/-- The two carriers freeze alike. -/
theorem freeze_equivBot (x : UndefNSet α) : (equivBot x).freeze = x.freeze := by
  cases x <;> rfl

/-- Relabelling top as bottom is not monotone, on every carrier: `full ≤ undef` above, not
below. -/
theorem not_monotone_equivBot : ¬ Monotone (equivBot : UndefNSet α → UndefNSetBot α) :=
  fun h => UndefNSetBot.not_defined_le_undef NSet'.univ (h (le_undef full))

/-- Relabelling bottom as top is not monotone, on every carrier: `undef ≤ full` below, not
above. -/
theorem not_monotone_equivBot_symm :
    ¬ Monotone (equivBot.symm : UndefNSetBot α → UndefNSet α) :=
  fun h => not_undef_le_defined NSet'.univ (h (UndefNSetBot.undef_le UndefNSetBot.full))

/-! ### The two partial and total meets

The top-tagged `UndefNSet.inter?` and the bottom-tagged `⊓` agree on ordinary pairs whenever the
intersection is admissible. They differ on disjoint pairs (outer `none` against the bottom) and on
the marker (neutral against absorbing). -/

/-- On ordinary pairs, a successful top-tagged `inter?` is the bottom-tagged meet. -/
theorem defined_inter?_eq_some_iff_inf {s t u : NSet' α} :
    (defined s).inter? (defined t) = some (defined u) ↔
      UndefNSetBot.defined s ⊓ UndefNSetBot.defined t = UndefNSetBot.defined u := by
  rw [defined_inter?_defined, UndefNSetBot.inf_defined_eq_defined_iff, ← NSet'.inter?_eq_some_iff]
  cases s.inter? t <;> simp

/-- On ordinary pairs, the top-tagged `inter?` fails exactly where the bottom-tagged meet is the
marker. -/
theorem defined_inter?_eq_none_iff_inf {s t : NSet' α} :
    (defined s).inter? (defined t) = none ↔
      UndefNSetBot.defined s ⊓ UndefNSetBot.defined t = UndefNSetBot.undef := by
  rw [defined_inter?_defined, UndefNSetBot.inf_defined_eq_undef_iff, ← NSet'.inter?_eq_none_iff]
  cases s.inter? t <;> simp

/-- The marker is neutral for the top-tagged `inter?` and absorbing for the bottom-tagged `⊓`. -/
theorem undef_inter?_full_ne_inf :
    (undef : UndefNSet α).inter? full = some full ∧
      (UndefNSetBot.undef ⊓ UndefNSetBot.full : UndefNSetBot α) = UndefNSetBot.undef :=
  ⟨rfl, rfl⟩

end UndefNSet

namespace UndefNSetBot

@[simp] theorem isDefined_defined (s : NSet' α) : IsDefined (defined s) := trivial
@[simp] theorem not_isDefined_undef : ¬ IsDefined (undef : UndefNSetBot α) := id
@[simp] theorem hasUndef_eq : (HasUndef.undef : UndefNSetBot α) = undef := rfl

theorem isDefined_iff {x : UndefNSetBot α} : IsDefined x ↔ x ≠ undef := by
  cases x <;> simp

@[simp] theorem isUndefined_iff {x : UndefNSetBot α} : IsUndefined x ↔ x = undef := by
  cases x <;> simp [IsUndefined]

theorem uniqueUndefined : UniqueUndefined (UndefNSetBot α) :=
  fun _ _ ha hb => (isUndefined_iff.mp ha).trans (isUndefined_iff.mp hb).symm

theorem belowDefined_undef : BelowDefined (undef : UndefNSetBot α) := fun x _ => undef_le x
theorem not_aboveDefined_undef : ¬ AboveDefined (undef : UndefNSetBot α) :=
  fun h => not_defined_le_undef NSet'.univ (h _ trivial)

@[simp] theorem freeze_eq (x : UndefNSetBot α) : (freeze x : NSet' α) = x.freeze := rfl
@[simp] theorem freeze_eq' (x : UndefNSetBot α) : (freeze x : Set α) = x.freeze' := rfl

theorem safeInclusion : SafeInclusion (defined : NSet' α → UndefNSetBot α) := fun _ => trivial

theorem fixesDefined : FixesDefined (Dst := NSet' α) (defined : NSet' α → UndefNSetBot α)
  | defined _, _ => rfl

theorem freezesUndefTo : FreezesUndefTo (Src := UndefNSetBot α) (NSet'.univ : NSet' α) := rfl

theorem freezesUndefTo' : FreezesUndefTo (Src := UndefNSetBot α) (Set.univ : Set α) := rfl

theorem resultDefined : ResultDefined (Src := UndefNSetBot α) (Dst := NSet' α) :=
  fun _ => trivial

theorem not_preservesUndefined : ¬ PreservesUndefined (freeze : UndefNSetBot α → NSet' α) :=
  resultDefined.not_preservesUndefined

/-- Monotone on the defined stratum. -/
theorem freeze_monotoneOn_defined :
    MonotoneOn (freeze : UndefNSetBot α → NSet' α) {x | IsDefined x} :=
  fun _ hx _ hy h => freeze_monotoneOn (isDefined_iff.mp hx) (isDefined_iff.mp hy) h

/-- With `undef` below the defined stratum, a monotone freeze must choose for `undef` something
below every frozen defined value; `univ` is not below `{a}` once `α` has a second value. -/
theorem freeze_not_monotone' [Nontrivial α] : ¬ Monotone (freeze : UndefNSetBot α → NSet' α) :=
  fun h => by
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    have := le_freeze_of_belowDefined h belowDefined_undef freezesUndefTo
      (s := defined (NSet'.singleton a)) trivial
    exact hab (Set.mem_singleton_iff.mp (NSet'.le_iff.mp this (Set.mem_univ b))).symm

theorem freezeStrict_fixesDefined [Nonempty α] {x : UndefNSetBot α} (hx : IsDefined x) :
    defined x.freezeStrict.toNSet' = x := by
  cases x
  exacts [rfl, absurd hx id]

theorem freeze_instance_unique (G : Freeze (UndefNSetBot α) (NSet' α))
    (hP : FixesDefined (F := G) (defined : NSet' α → UndefNSetBot α))
    (hc : FreezesUndefTo (F := G) (NSet'.univ : NSet' α)) : G = instFreezeNSet' :=
  ext_of_laws defined_injective uniqueUndefined hP fixesDefined hc freezesUndefTo

end UndefNSetBot

namespace NSet

@[simp] theorem isDefined (s : NSet α) : IsDefined s := trivial
theorem allDefined : AllDefined (NSet α) := isDefined

end NSet

namespace NSet'

@[simp] theorem isDefined (s : NSet' α) : IsDefined s := trivial
theorem allDefined : AllDefined (NSet' α) := isDefined

end NSet'

end Silmaril
