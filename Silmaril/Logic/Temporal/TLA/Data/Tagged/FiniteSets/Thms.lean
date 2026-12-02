module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.FiniteSets.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Sequences.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.FiniteSets

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

namespace SetData

theorem finite_iff_enum (s : SetData.{u}) : s.Finite ↔ ∃ xs, SetData.enum xs = s :=
  FiniteSetProofs.finite_iff_enum s

theorem finite_enum (xs : List Value.{u}) : (enum xs).Finite :=
  (finite_iff_enum _).mpr ⟨xs, rfl⟩

theorem Finite.of_subset {s t : SetData.{u}} (ht : t.Finite) (h : s.subset t) : s.Finite :=
  ht.subset (fun _ hx => h _ hx)

theorem Finite.union {s t : SetData.{u}} (hs : s.Finite) (ht : t.Finite) : (s.union t).Finite :=
  (Set.Finite.union hs ht).subset (fun _ hx => SetData.mem_union.mp hx)

theorem Finite.diff {s : SetData.{u}} (hs : s.Finite) (t : SetData.{u}) : (s.diff t).Finite :=
  hs.of_subset (fun _ hx => (SetData.mem_diff.mp hx).1)

theorem cardinality_of_finite {s : SetData.{u}} (hs : s.Finite) :
    s.cardinality = some s.elements.ncard := by simp [cardinality, hs]

theorem cardinality_of_infinite {s : SetData.{u}} (hs : ¬ s.Finite) :
    s.cardinality = none := by simp [cardinality, hs]

theorem cardinality_enum (xs : List Value.{u}) :
    (enum xs).cardinality = some ((@List.toFinset _ (Classical.decEq _) xs).card) :=
  FiniteSetProofs.cardinality_enum xs

@[simp] theorem cardinality_empty : (empty : SetData.{u}).cardinality = some 0 :=
  cardinality_enum []

/-- Removing any chosen member of a finite set reduces its cardinality by one. -/
theorem cardinality_remove {s : SetData.{u}} {x : Value.{u}} (hs : s.Finite) (hx : s.mem x) :
    ((s.diff (enum [x])).cardinality.map (· + 1)) = s.cardinality :=
  FiniteSetProofs.cardinality_remove hs hx

open Classical in
/-- The pinned `Cardinality` body uses this equation on each finite subset
of its input. Any fixed choice policy gives the same count. -/
theorem cardinality_reference (choice : Data.ChoicePolicy Value.{u}) (s : SetData.{u})
    (hs : s.Finite) :
    s.cardinality = if s = empty then some 0 else
      (s.diff (enum [choice.choose s.mem])).cardinality.map (1 + ·) :=
  FiniteSetProofs.cardinality_reference choice s hs

theorem not_finite_naturals : ¬ SetData.naturals.{u}.Finite :=
  FiniteSetProofs.not_finite_naturals

/-- The covering-sequence equation of the pinned `IsFiniteSet` body. -/
theorem finite_iff_cover (numeric : Unspecified.{u}) (sequence : SequencePolicy.{u}) (s : SetData.{u}) :
    s.Finite ↔ ∃ seq, s.sequences.mem seq ∧ ∀ x, s.mem x →
      ∃ i, i.mem (Value.interval numeric (.integer 1) (seq.len sequence)) ∧ seq.apply numeric i = x :=
  FiniteSetProofs.finite_iff_cover numeric sequence s

end SetData

namespace Value

variable (invalid : FiniteSetPolicy.{u}) {v : Value.{u}}

@[simp] theorem isFiniteSet_set (s : SetData.{u}) : isFiniteSet invalid (set s) = ofProp s.Finite := by
  simp [isFiniteSet]

theorem isFiniteSet_nonset (h : v.asSet = none) : isFiniteSet invalid v = invalid .isFiniteSet v := by
  simp [isFiniteSet, h]

theorem cardinality_set {s : SetData.{u}} {n : Nat} (h : s.cardinality = some n) :
    cardinality invalid (set s) = integer (Int.ofNat n) := by simp [cardinality, h]

theorem cardinality_infinite {s : SetData.{u}} (h : ¬ s.Finite) :
    cardinality invalid (set s) = invalid .cardinality (set s) := by
  simp [cardinality, SetData.cardinality_of_infinite h]

theorem cardinality_nonset (h : v.asSet = none) : cardinality invalid v = invalid .cardinality v := by
  simp [cardinality, h]

end Value
end Silmaril.Logic.Temporal.TLA.Data.Tagged
