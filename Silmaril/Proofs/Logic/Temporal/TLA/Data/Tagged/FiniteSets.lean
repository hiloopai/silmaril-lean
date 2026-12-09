module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.FiniteSets.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Sequences.Thms

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged.FiniteSetProofs

universe u

theorem elements_enum (xs : List Value.{u}) :
    (SetData.enum xs).elements = {x | x ∈ xs} :=
  Set.ext fun x => SetData.mem_enum x xs

theorem finite_iff_enum (s : SetData.{u}) : s.Finite ↔ ∃ xs, SetData.enum xs = s := by
  classical
  constructor
  · intro h
    change s.elements.Finite at h
    refine ⟨h.toFinset.toList, SetData.ext fun x => ?_⟩
    rw [SetData.mem_enum, Finset.mem_toList]
    exact Set.Finite.mem_toFinset h
  · rintro ⟨xs, rfl⟩
    change (SetData.enum xs).elements.Finite
    rw [elements_enum]
    exact xs.finite_toSet

theorem cardinality_enum (xs : List Value.{u}) :
    (SetData.enum xs).cardinality = some ((@List.toFinset _ (Classical.decEq _) xs).card) := by
  classical
  have h : (SetData.enum xs).elements = ↑xs.toFinset :=
    Set.ext fun x => (SetData.mem_enum x xs).trans List.mem_toFinset.symm
  have finite : (SetData.enum xs).Finite := (finite_iff_enum _).mpr ⟨xs, rfl⟩
  simp only [SetData.cardinality, ite_eq_left finite, h, Set.ncard_coe_finset]

theorem cardinality_remove {s : SetData.{u}} {x : Value.{u}} (hs : s.Finite) (hx : s.mem x) :
    ((s.diff (SetData.enum [x])).cardinality.map (· + 1)) = s.cardinality := by
  have h : (s.diff (SetData.enum [x])).elements = s.elements \ {x} := by
    ext y
    change (s.diff (SetData.enum [x])).mem y ↔ s.mem y ∧ y ≠ x
    simp
  have finite : (s.diff (SetData.enum [x])).Finite := by
    change (s.diff (SetData.enum [x])).elements.Finite
    rw [h]
    exact hs.subset Set.sdiff_subset
  have step := Set.ncard_sdiff_singleton_add_one (s := s.elements) hx hs
  simp [SetData.cardinality, hs, finite, h, step]

open Classical in
theorem cardinality_reference (choice : Data.ChoicePolicy Value.{u}) (s : SetData.{u})
    (hs : s.Finite) :
    s.cardinality = if s = SetData.empty then some 0 else
      (s.diff (SetData.enum [choice.choose s.mem])).cardinality.map (1 + ·) := by
  by_cases h : s = SetData.empty
  · rw [h, ite_eq_left rfl]
    exact cardinality_enum []
  · have existsMember : ∃ x, s.mem x := by
      by_contra! missing
      apply h
      change s = SetData.enum []
      exact SetData.ext (fun x => by simp [missing x])
    rw [ite_eq_right h, ← cardinality_remove hs (choice.witness existsMember)]
    simp [Nat.add_comm]

theorem not_finite_naturals : ¬ SetData.naturals.{u}.Finite := by
  let f : Nat → Value.{u} := fun n => .integer (Int.ofNat n)
  have injective : Function.Injective f := fun _ _ h =>
    Int.ofNat.inj (Value.integer_injective h)
  intro h
  apply Set.infinite_range_of_injective injective
  apply h.subset
  rintro _ ⟨n, rfl⟩
  exact SetData.integer_mem_naturals _ |>.mpr (Int.natCast_nonneg n)

private theorem tuple_cover (numeric : Unspecified.{u}) (sequence : SequencePolicy.{u})
    (xs : List Value.{u}) (x : Value.{u}) :
    (∃ i, i.mem (Value.interval numeric (.integer 1) ((Value.tuple xs).len sequence)) ∧
      (Value.tuple xs).apply numeric i = x) ↔ x ∈ xs := by
  simp only [Value.len_tuple, Value.interval_integer, Value.mem_set, SetData.mem_intRange]
  constructor
  · rintro ⟨_, ⟨k, rfl, lo, hi⟩, atKey⟩
    let j := (k - 1).toNat
    have hj : j < xs.length := by dsimp [j]; omega
    have hk : k = (↑(j + 1) : Int) := by dsimp [j]; omega
    have atIndex := Value.apply_function numeric (Graph.lookup_eq_some.mp (Graph.lookup_tuple xs hj))
    rw [hk, Value.tuple, atIndex] at atKey
    exact atKey ▸ List.getElem_mem hj
  · intro h
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
    refine ⟨.integer (↑(j + 1) : Int), ⟨_, rfl, by omega, by omega⟩, ?_⟩
    exact Value.apply_function numeric (Graph.lookup_eq_some.mp (Graph.lookup_tuple xs hj))

theorem finite_iff_cover (numeric : Unspecified.{u}) (sequence : SequencePolicy.{u}) (s : SetData.{u}) :
    s.Finite ↔ ∃ seq, s.sequences.mem seq ∧ ∀ x, s.mem x →
      ∃ i, i.mem (Value.interval numeric (.integer 1) (seq.len sequence)) ∧ seq.apply numeric i = x := by
  rw [finite_iff_enum]
  constructor
  · rintro ⟨xs, rfl⟩
    exact ⟨.tuple xs, SetData.tuple_mem_sequences.mpr (fun x => (SetData.mem_enum x xs).mpr),
      fun x hx => (tuple_cover numeric sequence xs x).mpr ((SetData.mem_enum x xs).mp hx)⟩
  · rintro ⟨seq, seqMem, covers⟩
    obtain ⟨xs, rfl, within⟩ := SetData.mem_sequences_iff_tuple.mp seqMem
    exact ⟨xs, SetData.ext fun x => (SetData.mem_enum x xs).trans
      ⟨within x, fun hx => (tuple_cover numeric sequence xs x).mp (covers x hx)⟩⟩

end Silmaril.Logic.Temporal.TLA.Data.Tagged.FiniteSetProofs
