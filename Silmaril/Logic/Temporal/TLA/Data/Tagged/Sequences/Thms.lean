module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Sequences.Defs
public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Thms
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.Sequences
import Silmaril.Proofs.Logic.Temporal.TLA.Data.Tagged.SequenceSlices

public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

theorem Graph.tuple_of_domain {g : Graph.{u}} {n : Nat} (hd : g.domain = SetData.intRange 1 n) :
    ∃ xs : List Value.{u}, xs.length = n ∧ Graph.tuple xs = g :=
  SequenceProofs.tuple_of_domain hd

theorem SetData.mem_sequences {s : SetData.{u}} {v : Value.{u}} :
    s.sequences.mem v ↔ ∃ n : Nat, ((SetData.intRange 1 n).functionSet s).mem v :=
  SequenceProofs.mem_sequences

theorem SetData.mem_sequences_iff_tuple {s : SetData.{u}} {v : Value.{u}} :
    s.sequences.mem v ↔ ∃ xs : List Value.{u}, Value.tuple xs = v ∧ ∀ x ∈ xs, s.mem x :=
  SequenceProofs.mem_sequences_iff_tuple

namespace Value

theorem tuple_injective : Function.Injective tuple.{u} :=
  function_injective.comp Graph.tuple_injective

end Value

theorem SetData.tuple_mem_sequences {s : SetData.{u}} {xs : List Value.{u}} :
    s.sequences.mem (Value.tuple xs) ↔ ∀ x ∈ xs, s.mem x := by
  simp [SetData.mem_sequences_iff_tuple, Value.tuple_injective.eq_iff]

namespace Value

theorem asSequence_eq_some {s : Value.{u}} {xs : List Value.{u}} :
    s.asSequence = some xs ↔ tuple xs = s :=
  decode_eq_some tuple_injective

theorem asSequence_eq_none {s : Value.{u}} :
    s.asSequence = none ↔ ¬ ∃ g : Graph.{u}, function g = s ∧
      ∃ n : Nat, g.domain = SetData.intRange 1 n :=
  SequenceProofs.asSequence_eq_none

@[simp] theorem asSequence_tuple (xs : List Value.{u}) : (tuple xs).asSequence = some xs :=
  asSequence_eq_some.mpr rfl

variable (invalid : SequencePolicy.{u}) {s e x : Value.{u}}

@[simp] theorem seq_set (s : SetData.{u}) : seq invalid (set s) = set s.sequences := by
  simp [seq]

theorem seq_nonset (h : s.asSet = none) : seq invalid s = invalid .seq [s] := by
  simp [seq, h]

@[simp] theorem len_tuple (xs : List Value.{u}) : len invalid (tuple xs) = integer xs.length := by
  simp [len]

theorem len_nonsequence (h : s.asSequence = none) : len invalid s = invalid .len [s] := by
  simp [len, h]

@[simp] theorem append_tuple (xs : List Value.{u}) (e : Value.{u}) :
    append invalid (tuple xs) e = tuple (xs ++ [e]) := by
  simp [append]

theorem append_nonsequence (h : s.asSequence = none) : append invalid s e = invalid .append [s, e] := by
  simp [append, h]

theorem head_function {g : Graph.{u}} (h : g.relates (.integer 1) x) :
    head invalid (function g) = x :=
  apply_function _ h

theorem head_missing {g : Graph.{u}} (h : ¬ g.domain.mem (.integer 1)) :
    head invalid (function g) = invalid .head [function g] :=
  apply_missing _ h

theorem head_nonfunction (h : s.asFunction = none) : head invalid s = invalid .head [s] :=
  apply_nonfunction _ h

@[simp] theorem head_cons (x : Value.{u}) (xs : List Value.{u}) :
    head invalid (tuple (x :: xs)) = x :=
  head_function invalid (Graph.lookup_eq_some.mp (Graph.lookup_tuple (x :: xs) (i := 0) (by simp)))

@[simp] theorem head_empty : head invalid (tuple []) = invalid .head [tuple []] :=
  head_missing invalid (by simp [SetData.mem_intRange, integer_injective.eq_iff])

@[simp] theorem tail_cons (x : Value.{u}) (xs : List Value.{u}) :
    tail invalid (tuple (x :: xs)) = tuple xs := by
  simp [tail]

@[simp] theorem tail_empty : tail invalid (tuple []) = invalid .tail [tuple []] := by
  simp [tail]

theorem tail_nonsequence (h : s.asSequence = none) : tail invalid s = invalid .tail [s] := by
  simp [tail, h]

theorem selectSeq_nonsequence (test : Value.{u} → Value.{u}) (h : s.asSequence = none) :
    s.selectSeq test = none := by simp [selectSeq, h]

theorem selectSeq_nonboolean (test : Value.{u} → Value.{u}) (xs : List Value.{u})
    (hx : x ∈ xs) (bad : ∀ b : Bool, test x ≠ boolean b) :
    (tuple xs).selectSeq test = none := by
  have h : ¬ ∀ y ∈ xs, ∃ b : Bool, test y = boolean b := fun all => (all x hx).elim bad
  simp only [selectSeq, asSequence_tuple, ite_eq_right h]

theorem selectSeq_tuple (test : Value.{u} → Value.{u}) (keep : Value.{u} → Bool)
    (xs : List Value.{u}) (agrees : ∀ x ∈ xs, test x = boolean (keep x)) :
    (tuple xs).selectSeq test = some (tuple (xs.filter keep)) :=
  SequenceProofs.selectSeq_tuple test keep xs agrees

end Value

/-- The pinned `F` recurrence preserves the order and multiplicity of the
entries that pass the test. -/
theorem selectSeqPrefix_eq_filter {α : Type u} (keep : α → Bool) (xs : List α) :
    selectSeqPrefix keep xs = xs.filter keep :=
  SequenceProofs.selectSeqPrefix_eq_filter keep xs

theorem selectSeqPrefix_snoc {α : Type u} (keep : α → Bool) (xs : List α) (x : α) :
    selectSeqPrefix keep (xs ++ [x]) =
      if keep x then selectSeqPrefix keep xs ++ [x] else selectSeqPrefix keep xs := by
  simp [selectSeqPrefix, List.foldl_append]

theorem Value.selectSeq_reference (test : Value.{u} → Value.{u}) (keep : Value.{u} → Bool)
    (xs : List Value.{u}) (agrees : ∀ x ∈ xs, test x = boolean (keep x)) :
    (tuple xs).selectSeq test = some (tuple (selectSeqPrefix keep xs)) := by
  rw [selectSeqPrefix_eq_filter, selectSeq_tuple test keep xs agrees]


/-! ### Reference `Len`, `\o` and `SubSeq` bodies

These equations describe the pinned bodies on tagged values. The numeric
policy supplies every `DOMAIN`, application, arithmetic and interval result
outside the integer and function cases. -/

namespace Value

variable (policy : Unspecified.{u})

/-- Application of a tuple at an in-range integer key. -/
theorem apply_tuple_of_mem (xs : List Value.{u}) {k : Int} (lo : 1 ≤ k) (hi : k ≤ xs.length) :
    apply policy (tuple xs) (integer k) = xs[(k - 1).toNat]'(by omega) :=
  SequenceSliceProofs.apply_tuple_of_mem policy xs lo hi

/-- Application of a tuple outside `1..Len(s)` uses the fixed application policy. -/
theorem apply_tuple_of_not_mem (xs : List Value.{u}) {k : Int} (h : ¬ (1 ≤ k ∧ k ≤ xs.length)) :
    apply policy (tuple xs) (integer k) = policy .apply [tuple xs, integer k] :=
  SequenceSliceProofs.apply_tuple_of_not_mem policy xs h

/-- On a tuple the reference `Len` choice is the tuple length, for every choice policy. -/
theorem lenChoice_tuple (choice : Data.ChoicePolicy Value.{u}) (xs : List Value.{u}) :
    lenChoice policy choice (tuple xs) = integer xs.length :=
  SequenceSliceProofs.lenChoice_tuple policy choice xs

/-- When no `1..n` is the operand's `DOMAIN`, `Len` is the shared no-witness choice. -/
theorem lenChoice_of_no_length (choice : Data.ChoicePolicy Value.{u}) {s : Value.{u}}
    (h : ∀ n : Nat, s.domain policy ≠ interval policy (integer 1) (integer n)) :
    lenChoice policy choice s = choice.noWitness :=
  SequenceSliceProofs.lenChoice_of_no_length policy choice h

/-- Concatenation of two tuples at their lengths. -/
theorem concatBody_tuple (xs ys : List Value.{u}) :
    concatBody policy (tuple xs) (tuple ys) xs.length ys.length = tuple (xs ++ ys) :=
  SequenceSliceProofs.concatBody_tuple policy xs ys

/-- Every slice with `n < m` is `<<>>`, including `n = m - 1`, whatever `s` is. -/
theorem subSeq_of_lt (s : Value.{u}) {m n : Int} (h : n < m) : subSeq policy s m n = tuple [] :=
  SequenceSliceProofs.subSeq_of_lt policy s h

/-- Position `i` of `SubSeq(s, m, n)` is the reference application `s[i + m - 1]`. -/
theorem apply_subSeq (outer : Unspecified.{u}) (s : Value.{u}) {m n i : Int}
    (lo : 1 ≤ i) (hi : i ≤ 1 + (n - m)) :
    apply outer (subSeq policy s m n) (integer i) = apply policy s (integer (i + m - 1)) :=
  SequenceSliceProofs.apply_subSeq policy outer s lo hi

/-- A position whose source index lies outside `DOMAIN s` takes the fixed application policy. -/
theorem apply_subSeq_outside (outer : Unspecified.{u}) (xs : List Value.{u}) {m n i : Int}
    (lo : 1 ≤ i) (hi : i ≤ 1 + (n - m)) (outside : ¬ (1 ≤ i + m - 1 ∧ i + m - 1 ≤ xs.length)) :
    apply outer (subSeq policy (tuple xs) m n) (integer i) =
      policy .apply [tuple xs, integer (i + m - 1)] := by
  rw [apply_subSeq policy outer _ lo hi, apply_tuple_of_not_mem policy xs outside]

/-- In-domain slices `1 ≤ m ≤ n + 1 ≤ Len(s) + 1` are the corresponding list slices. -/
theorem subSeq_tuple (xs : List Value.{u}) {m n : Int} (lo : 1 ≤ m) (hi : n ≤ xs.length)
    (ordered : m ≤ n + 1) :
    subSeq policy (tuple xs) m n = tuple ((xs.drop (m - 1).toNat).take (n + 1 - m).toNat) :=
  SequenceSliceProofs.subSeq_tuple policy xs lo hi ordered

theorem subSeq_prefix (xs : List Value.{u}) {k : Nat} (h : k ≤ xs.length) :
    subSeq policy (tuple xs) 1 k = tuple (xs.take k) := by
  rw [subSeq_tuple policy xs le_rfl (by omega) (by omega)]; simp

theorem subSeq_suffix (xs : List Value.{u}) {k : Nat} (h : k ≤ xs.length) :
    subSeq policy (tuple xs) (k + 1) xs.length = tuple (xs.drop k) := by
  rw [subSeq_tuple policy xs (by omega) le_rfl (by omega), show ((k : Int) + 1 - 1).toNat = k by omega,
    List.take_of_length_le (by simp; omega)]

theorem subSeq_whole (xs : List Value.{u}) : subSeq policy (tuple xs) 1 xs.length = tuple xs := by
  simpa using subSeq_prefix policy xs le_rfl

/-- Adjacent slices at any split point `k` concatenate back to the sequence. -/
theorem concatBody_subSeq_adjacent (xs : List Value.{u}) {k : Nat} (h : k ≤ xs.length) :
    concatBody policy (subSeq policy (tuple xs) 1 k) (subSeq policy (tuple xs) (k + 1) xs.length)
      k (xs.length - k : Nat) = tuple xs := by
  have := concatBody_tuple policy (xs.take k) (xs.drop k)
  rwa [List.length_take_of_le h, List.length_drop, List.take_append_drop, ← subSeq_prefix policy xs h,
    ← subSeq_suffix policy xs h] at this

/-- The `Tail` arm at an integer length is `SubSeq(s, 2, n)`, for every `s`. -/
theorem tailBody_eq_subSeq (s : Value.{u}) (n : Int) : tailBody policy s n = subSeq policy s 2 n := by
  simp only [tailBody, subSeq, sub_integer, show (1 : Int) + (n - 2) = n - 1 by omega]
  rfl

/-- On a nonempty tuple at its length, the `Tail` arm drops the first element. -/
theorem tailBody_cons (x : Value.{u}) (xs : List Value.{u}) :
    tailBody policy (tuple (x :: xs)) (x :: xs).length = tuple xs := by
  simpa using tailBody_eq_subSeq policy _ _ ▸ subSeq_suffix policy (x :: xs) (k := 1) (by simp)

end Value

end Silmaril.Logic.Temporal.TLA.Data.Tagged
