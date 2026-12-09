module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Sequences.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Thms

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged.SequenceSliceProofs

universe u

variable (policy : Unspecified.{u})

theorem apply_tuple_of_mem (xs : List Value.{u}) {k : Int} (lo : 1 ≤ k) (hi : k ≤ xs.length) :
    Value.apply policy (Value.tuple xs) (.integer k) = xs[(k - 1).toNat]'(by omega) := by
  have h := Graph.lookup_tuple xs (i := (k - 1).toNat) (by omega)
  have key : ((↑((k - 1).toNat + 1)) : Int) = k := by omega
  rw [key] at h
  exact Value.apply_function _ (Graph.lookup_eq_some.mp h)

theorem apply_tuple_of_not_mem (xs : List Value.{u}) {k : Int} (h : ¬ (1 ≤ k ∧ k ≤ xs.length)) :
    Value.apply policy (Value.tuple xs) (.integer k) = policy .apply [Value.tuple xs, .integer k] :=
  Value.apply_missing _ (by rw [Graph.domain_tuple, SetData.integer_mem_intRange]; exact h)

theorem lenChoice_tuple (choice : Data.ChoicePolicy Value.{u}) (xs : List Value.{u}) :
    Value.lenChoice policy choice (.tuple xs) = .integer xs.length := by
  have witness : (Value.integer.{u} xs.length).mem (.set SetData.naturals) ∧
      (Value.tuple xs).domain policy =
        Value.interval policy (.integer 1) (.integer xs.length) :=
    ⟨Value.mem_set.mpr (SetData.mem_naturals.mpr ⟨xs.length, rfl⟩), by simp [Value.tuple]⟩
  obtain ⟨nat, range⟩ := choice.witness (p := fun n => n.mem (.set SetData.naturals) ∧
    (Value.tuple xs).domain policy = Value.interval policy (.integer 1) n) ⟨_, witness⟩
  change (Value.lenChoice policy choice (.tuple xs)).mem (.set SetData.naturals) at nat
  change (Value.tuple xs).domain policy =
    Value.interval policy (.integer 1) (Value.lenChoice policy choice (.tuple xs)) at range
  obtain ⟨n, hn⟩ := SetData.mem_naturals.mp (Value.mem_set.mp nat)
  rw [← hn] at range ⊢
  have ranges : SetData.intRange.{u} 1 xs.length = SetData.intRange 1 n :=
    Value.set_injective (by simpa [Value.tuple] using range)
  have le {a b : Nat} (same : SetData.intRange.{u} 1 a = SetData.intRange 1 b) : a ≤ b := by
    by_cases zero : a = 0
    · omega
    have point := (SetData.integer_mem_intRange.{u} 1 a a).mpr ⟨by omega, le_rfl⟩
    rw [same] at point
    have := ((SetData.integer_mem_intRange.{u} 1 b a).mp point).2
    omega
  rw [Nat.le_antisymm (le ranges.symm) (le ranges)]

theorem lenChoice_of_no_length (choice : Data.ChoicePolicy Value.{u}) {s : Value.{u}}
    (h : ∀ n : Nat, s.domain policy ≠ Value.interval policy (.integer 1) (.integer n)) :
    Value.lenChoice policy choice s = choice.noWitness := by
  unfold Value.lenChoice Data.ChoicePolicy.noWitness
  congr 1
  funext n
  apply propext
  constructor
  · rintro ⟨nat, range⟩
    obtain ⟨k, rfl⟩ := SetData.mem_naturals.mp (Value.mem_set.mp nat)
    exact h k range
  · exact False.elim

/-- The intervals `1..k` for every `k ≤ 0` are the same empty set. -/
theorem intRange_of_nonpos {k : Int} (h : k ≤ 0) :
    SetData.intRange.{u} 1 k = SetData.intRange 1 0 :=
  SetData.ext fun x => by
    simp only [SetData.mem_intRange]
    constructor <;> rintro ⟨n, rfl, lo, hi⟩ <;> exact ⟨n, rfl, lo, by omega⟩

theorem subSeq_of_lt (s : Value.{u}) {m n : Int} (h : n < m) :
    Value.subSeq policy s m n = .tuple [] := by
  unfold Value.subSeq Value.tuple
  apply congrArg Value.function
  apply Graph.ext_of_domain_lookup
  · rw [Graph.domain_ofFn, Graph.domain_tuple, intRange_of_nonpos (by omega)]
    rfl
  · intro x hx
    rw [Graph.domain_ofFn, SetData.mem_intRange] at hx
    obtain ⟨_, _, lo, hi⟩ := hx
    omega

theorem apply_subSeq (outer : Unspecified.{u}) (s : Value.{u}) {m n i : Int}
    (lo : 1 ≤ i) (hi : i ≤ 1 + (n - m)) :
    Value.apply outer (Value.subSeq policy s m n) (.integer i) =
      Value.apply policy s (.integer (i + m - 1)) := by
  unfold Value.subSeq
  rw [Value.apply_function _ (Graph.lookup_eq_some.mp
    (Graph.lookup_ofFn ((SetData.integer_mem_intRange 1 _ i).mpr ⟨lo, hi⟩)))]
  simp only [Value.sub_integer, Value.add_integer, Int.add_sub_assoc]

theorem subSeq_tuple (xs : List Value.{u}) {m n : Int} (lo : 1 ≤ m) (hi : n ≤ xs.length)
    (ordered : m ≤ n + 1) :
    Value.subSeq policy (.tuple xs) m n =
      .tuple ((xs.drop (m - 1).toNat).take (n + 1 - m).toNat) := by
  unfold Value.subSeq
  conv => rhs; unfold Value.tuple
  apply congrArg Value.function
  apply Graph.ext_of_domain_lookup
  · rw [Graph.domain_ofFn, Graph.domain_tuple]
    congr 1
    simp only [List.length_take, List.length_drop]
    omega
  · intro x hx
    rw [Graph.domain_ofFn, SetData.mem_intRange] at hx
    obtain ⟨i, rfl, lo', hi'⟩ := hx
    rw [Graph.lookup_ofFn ((SetData.integer_mem_intRange 1 _ i).mpr ⟨lo', hi'⟩)]
    let j := (i - 1).toNat
    have hj : j < ((xs.drop (m - 1).toNat).take (n + 1 - m).toNat).length := by
      simp only [List.length_take, List.length_drop]
      omega
    have h := Graph.lookup_tuple _ hj
    have key : ((↑(j + 1)) : Int) = i := by omega
    rw [key] at h
    rw [h]
    simp only [Value.add_integer, Value.sub_integer]
    rw [apply_tuple_of_mem policy xs (by omega) (by omega)]
    simp only [List.getElem_take, List.getElem_drop]
    congr 2
    omega

theorem concatBody_tuple (xs ys : List Value.{u}) :
    Value.concatBody policy (.tuple xs) (.tuple ys) xs.length ys.length = .tuple (xs ++ ys) := by
  classical
  unfold Value.concatBody
  conv => rhs; unfold Value.tuple
  apply congrArg Value.function
  apply Graph.ext_of_domain_lookup
  · rw [Graph.domain_ofFn, Graph.domain_tuple, List.length_append]
    simp
  · intro x hx
    rw [Graph.domain_ofFn, SetData.mem_intRange] at hx
    obtain ⟨k, rfl, lo, hi⟩ := hx
    rw [Graph.lookup_ofFn ((SetData.integer_mem_intRange 1 _ k).mpr ⟨lo, hi⟩)]
    let i := (k - 1).toNat
    have hi' : i < (xs ++ ys).length := by simp; omega
    have h := Graph.lookup_tuple (xs ++ ys) hi'
    have key : ((↑(i + 1)) : Int) = k := by omega
    rw [key] at h
    rw [h, Value.le_integer, Value.isTrue_ofProp]
    by_cases inside : k ≤ xs.length
    · rw [ite_eq_left inside, apply_tuple_of_mem policy xs lo inside,
        List.getElem_append_left (by omega)]
    · rw [ite_eq_right inside, Value.sub_integer, apply_tuple_of_mem policy ys (by omega) (by omega),
        List.getElem_append_right (by omega)]
      congr 2
      omega

end Silmaril.Logic.Temporal.TLA.Data.Tagged.SequenceSliceProofs
