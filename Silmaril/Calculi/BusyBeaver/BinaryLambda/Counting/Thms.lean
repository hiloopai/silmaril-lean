module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Defs
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Counting

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting

/-- The enumeration contains exactly the well-scoped terms of the given bit length. -/
theorem mem_terms_iff (m n : Nat) (t : Term) :
    t ∈ terms m n ↔ WellScoped m t ∧ (encode t).length = n :=
  Proofs.mem_terms_iff m n t

/-- Each term in the enumeration occurs once. -/
theorem terms_nodup (m n : Nat) : (terms m n).Nodup :=
  Proofs.terms_nodup m n

@[simp] theorem count_zero (m : Nat) : count m 0 = 0 := by simp [count, terms]

@[simp] theorem count_one (m : Nat) : count m 1 = 0 := by simp [count, terms]

/-- The exact bounded-context recurrence from Grygiel and Lescanne, §4.
The variable contributes one exactly when `n < m`. Abstraction adds one
binder, and application sums the ordered products over the left subterm sizes. -/
theorem count_succ_succ (m n : Nat) :
    count m (n + 2) = (if n < m then 1 else 0) + count (m + 1) n +
      ((List.finRange (n + 1)).map fun k => count m k.val * count m (n - k.val)).sum :=
  Proofs.count_succ_succ m n

/-- Every term of at most `m + 1` bits fits in a context of `m` outer binders. -/
theorem wellScoped_of_length_le (m : Nat) (t : Term)
    (h : (encode t).length ≤ m + 1) : WellScoped m t :=
  Proofs.wellScoped_of_length_le m t h

/-- The bounded count reaches the unrestricted count when `n ≤ m + 1`. -/
theorem count_eq_countAll (m n : Nat) (h : n ≤ m + 1) : count m n = countAll n :=
  Proofs.count_eq_countAll m n h

@[simp] theorem countAll_zero : countAll 0 = 0 := count_zero _

@[simp] theorem countAll_one : countAll 1 = 0 := count_one _

/-- The exact unrestricted recurrence from Grygiel and Lescanne, §5. -/
theorem countAll_succ_succ (n : Nat) :
    countAll (n + 2) = 1 + countAll n +
      ((List.finRange (n + 1)).map fun k => countAll k.val * countAll (n - k.val)).sum :=
  Proofs.countAll_succ_succ n

/-- A term has a rank exactly when its scope and encoded size match the enumeration. -/
theorem exists_unrank_iff (m n : Nat) (t : Term) :
    (∃ rank : Fin (count m n), unrank m n rank = t) ↔
      WellScoped m t ∧ (encode t).length = n :=
  Proofs.exists_unrank_iff m n t

/-- A binary encoding determines its rank uniquely, by exact decoding. -/
theorem encode_unrank_injective (m n : Nat) :
    Function.Injective (fun rank : Fin (count m n) => encode (unrank m n rank)) :=
  Proofs.encode_unrank_injective m n

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting
