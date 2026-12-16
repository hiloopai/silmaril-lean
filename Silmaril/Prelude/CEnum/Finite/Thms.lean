module

public import Silmaril.Prelude.CEnum.Finite.Defs
import Silmaril.Proofs.Prelude.CEnum.Finite

/-! # Declaration order, exact integer decoding and canonical code sets -/

@[expose] public section
namespace Silmaril.CEnum

universe u
variable {T : Type u} [CEnum T] [Ordinal T]

@[simp] theorem codeAt_variant (x : T) : codeAt T (variant x) = flatten x :=
  congrArg encode (Ordinal.tagAt_index _)

@[simp] theorem index?_codeAt (i : Fin (Ordinal.count T)) : index? T (codeAt T i) = some i := by
  simp only [index?, codeAt, decode_encode, Option.map_some, Ordinal.index_tagAt]

theorem codeAt_injective : Function.Injective (codeAt T) := by
  intro i j h
  simpa only [index?_codeAt, Option.some.injEq] using congrArg (index? T) h

theorem variant_eq_iff (x y : T) : variant x = variant y ↔ flatten x = flatten y := by
  rw [← codeAt_variant, ← codeAt_variant]
  exact ⟨congrArg (codeAt T), fun h => codeAt_injective h⟩

theorem index?_eq_some_iff (c : Code T) (i : Fin (Ordinal.count T)) :
    index? T c = some i ↔ codeAt T i = c := by
  refine ⟨fun h => ?_, fun h => h ▸ index?_codeAt i⟩
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (congrArg encode (Ordinal.tagAt_index t)).trans (encode_decode ht)

theorem index?_eq_none_iff (c : Code T) : index? T c = none ↔ ¬Valid T c := by
  unfold index? Valid
  cases decode c <;> simp

variable [IntegerCode (Code T)]

@[simp] theorem intCodeAt_variant (x : T) : intCodeAt T (variant x) = intCode x :=
  congrArg IntegerCode.toInt (codeAt_variant x)

theorem intCodeAt_injective : Function.Injective (intCodeAt T) :=
  fun _ _ h => codeAt_injective (IntegerCode.injective h)

@[simp] theorem length_sortedCodes : (sortedCodes T).length = Ordinal.count T := by
  simp [sortedCodes, declaredCodes]

theorem mem_sortedCodes (c : Int) :
    c ∈ sortedCodes T ↔ ∃ i, intCodeAt T i = c := by
  simp [sortedCodes, declaredCodes, List.mem_mergeSort]

theorem sortedCodes_strict : (sortedCodes T).Pairwise (· < ·) := by
  apply Proofs.CEnum.sorted
  exact List.pairwise_map.mpr ((List.nodup_finRange _).imp fun ne h => ne (intCodeAt_injective h))

theorem sortedCodes_nodup : (sortedCodes T).Nodup :=
  sortedCodes_strict.imp fun h => Int.ne_of_lt h

/-- Any strictly increasing enumeration of the same integers is the canonical one. -/
theorem sortedCodes_unique (xs : List Int) (hs : xs.Pairwise (· < ·))
    (hm : ∀ c, c ∈ xs ↔ ∃ i, intCodeAt T i = c) : sortedCodes T = xs :=
  Proofs.CEnum.unique sortedCodes_strict hs fun c => (mem_sortedCodes c).trans (hm c).symm

theorem sortedCodes_perm : (sortedCodes T).Perm (declaredCodes T) := List.mergeSort_perm _ _

/-- A kernel-checkable certificate for a concrete table, without evaluating merge sort. -/
theorem sortedCodes_eq_of_perm (xs : List Int) (hs : xs.Pairwise (· < ·))
    (hp : (declaredCodes T).Perm xs) : sortedCodes T = xs :=
  Proofs.CEnum.unique sortedCodes_strict hs fun _ => (sortedCodes_perm.trans hp).mem_iff

theorem indexInt?_eq_some_iff (c : Int) (i : Fin (Ordinal.count T)) :
    indexInt? T c = some i ↔ intCodeAt T i = c :=
  Proofs.CEnum.find_index _ intCodeAt_injective c i

@[simp] theorem indexInt?_intCodeAt (i : Fin (Ordinal.count T)) :
    indexInt? T (intCodeAt T i) = some i :=
  (indexInt?_eq_some_iff _ _).mpr rfl

theorem indexInt?_isSome (c : Int) : (indexInt? T c).isSome ↔ c ∈ sortedCodes T := by
  simp only [Option.isSome_iff_exists, indexInt?_eq_some_iff, mem_sortedCodes]

/-- On representable words the exact integer decoder preserves the old decoder. -/
@[simp] theorem indexInt?_toInt (c : Code T) :
    indexInt? T (IntegerCode.toInt c) = index? T c := by
  apply Option.ext; intro i
  rw [indexInt?_eq_some_iff, index?_eq_some_iff]
  exact ⟨fun h => IntegerCode.injective h, congrArg IntegerCode.toInt⟩

theorem toInt_mem_sortedCodes (c : Code T) : IntegerCode.toInt c ∈ sortedCodes T ↔ Valid T c := by
  rw [← indexInt?_isSome, indexInt?_toInt]
  simp [index?, Valid]

universe v
variable {U : Type v} [CEnum U] [Ordinal U] [IntegerCode (Code U)]

theorem sortedCodes_eq_iff :
    sortedCodes T = sortedCodes U ↔ ∀ c, c ∈ sortedCodes T ↔ c ∈ sortedCodes U :=
  ⟨fun h c => by rw [h], Proofs.CEnum.unique sortedCodes_strict sortedCodes_strict⟩

section Values

variable {S : Type} [CEnum S] [Ordinal S] [IntegerCode (Code S)] [Finite S]

@[simp] theorem fromIndex_variant (x : S) : fromIndex S (variant x) = x := by
  simp only [fromIndex, variant, Ordinal.tagAt_index, Finite.restore_project]

@[simp] theorem variant_fromIndex (i : Fin (Ordinal.count S)) : variant (fromIndex S i) = i := by
  simp only [fromIndex, variant, Finite.project_restore, Ordinal.index_tagAt]

@[simp] theorem intCode_fromIndex (i : Fin (Ordinal.count S)) :
    intCode (fromIndex S i) = intCodeAt S i := by
  rw [← intCodeAt_variant, variant_fromIndex]

theorem intCode_injective : Function.Injective (intCode (T := S)) := by
  intro x y h
  exact (fromIndex_variant x).symm.trans ((congrArg (fromIndex S)
    ((variant_eq_iff _ _).mpr (IntegerCode.injective h))).trans (fromIndex_variant y))

theorem mem_sortedCodes_iff_value (c : Int) :
    c ∈ sortedCodes S ↔ ∃ x : S, intCode x = c := by
  rw [mem_sortedCodes]
  exact ⟨fun ⟨i, h⟩ => ⟨fromIndex S i, (intCode_fromIndex i).trans h⟩,
    fun ⟨x, h⟩ => ⟨variant x, (intCodeAt_variant x).trans h⟩⟩

@[simp] theorem decodeInt?_intCode (x : S) : decodeInt? S (intCode x) = some x := by
  simp only [decodeInt?, ← intCodeAt_variant, indexInt?_intCodeAt, Option.map_some, fromIndex_variant]

theorem decodeInt?_eq_some_iff (c : Int) (x : S) : decodeInt? S c = some x ↔ intCode x = c := by
  refine ⟨fun h => ?_, fun h => h ▸ decodeInt?_intCode x⟩
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (intCode_fromIndex i).trans ((indexInt?_eq_some_iff c i).mp hi)

theorem decodeInt?_isSome (c : Int) : (decodeInt? S c).isSome ↔ c ∈ sortedCodes S := by
  simp only [Option.isSome_iff_exists, decodeInt?_eq_some_iff, mem_sortedCodes_iff_value]

variable {V : Type} [CEnum V] [Ordinal V] [IntegerCode (Code V)] [Finite V]

/-- The unique value with the same integer. Neither labels, ordinals nor
storage kinds must agree. The proof of equal code sets is erased. -/
def rename (same : sortedCodes S = sortedCodes V) (x : S) : V :=
  (decodeInt? V (intCode x)).get ((decodeInt?_isSome _).mpr
    (same ▸ (mem_sortedCodes_iff_value _).mpr ⟨x, rfl⟩))

@[simp] theorem intCode_rename (same : sortedCodes S = sortedCodes V) (x : S) :
    intCode (rename same x) = intCode x :=
  (decodeInt?_eq_some_iff _ _).mp (Option.some_get _).symm

@[simp] theorem rename_back (same : sortedCodes S = sortedCodes V) (x : S) :
    rename same.symm (rename same x) = x := by
  apply intCode_injective
  simp only [intCode_rename]

theorem rename_unique (same : sortedCodes S = sortedCodes V) (f : S → V)
    (hf : ∀ x, intCode (f x) = intCode x) : f = rename same :=
  funext fun x => intCode_injective ((hf x).trans (intCode_rename same x).symm)

theorem sortedCodes_eq_of_maps (f : S → V) (g : V → S)
    (hf : ∀ x, intCode (f x) = intCode x) (hg : ∀ y, intCode (g y) = intCode y) :
    sortedCodes S = sortedCodes V := by
  apply sortedCodes_eq_iff.mpr; intro c; rw [mem_sortedCodes_iff_value, mem_sortedCodes_iff_value]
  exact ⟨fun ⟨x, h⟩ => ⟨f x, (hf x).trans h⟩, fun ⟨y, h⟩ => ⟨g y, (hg y).trans h⟩⟩

end Values
end Silmaril.CEnum
