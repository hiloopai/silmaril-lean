module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Defs
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Thms

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Proofs

private theorem encode_length_ge_two (t : Term) : 2 ≤ (encode t).length := by
  cases t <;> simp [encode] <;> omega

private theorem mem_variable_block (m n : Nat) (t : Term) :
    t ∈ (if n < m then [Term.var n] else []) ↔ n < m ∧ Term.var n = t := by
  by_cases h : n < m <;> simp [h, eq_comm]

theorem mem_terms_iff (m n : Nat) (t : Term) :
    t ∈ terms m n ↔ WellScoped m t ∧ (encode t).length = n := by
  match n with
  | 0 | 1 =>
    have h := encode_length_ge_two t
    simp only [terms, List.not_mem_nil, false_iff, not_and]
    omega
  | n + 2 =>
    simp only [terms, List.mem_append, List.mem_map, List.mem_flatMap,
      List.mem_finRange, true_and, mem_variable_block]
    cases t with
    | var i =>
      simp [WellScoped, encode]
      omega
    | lam body =>
      simpa [WellScoped, encode] using mem_terms_iff (m + 1) n body
    | app fn arg =>
      simp [WellScoped, encode]
      constructor
      · rintro ⟨k, hfn, harg⟩
        have hk := k.isLt
        obtain ⟨hf, hleft⟩ := (mem_terms_iff m k.val fn).mp hfn
        obtain ⟨ha, hright⟩ := (mem_terms_iff m (n - k.val) arg).mp harg
        exact ⟨⟨hf, ha⟩, by omega⟩
      · rintro ⟨⟨hf, ha⟩, hlen⟩
        let k : Fin (n + 1) := ⟨(encode fn).length, by omega⟩
        have hk := k.isLt
        exact ⟨k, (mem_terms_iff m k.val fn).mpr ⟨hf, rfl⟩,
          (mem_terms_iff m (n - k.val) arg).mpr ⟨ha, by dsimp [k]; omega⟩⟩
termination_by n
decreasing_by all_goals omega

theorem terms_nodup (m n : Nat) : (terms m n).Nodup := by
  match n with
  | 0 | 1 => simp [terms]
  | n + 2 =>
    rw [terms, List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · exact (terms_nodup (m + 1) n).map Term.lam (fun _ _ h heq => h (Term.lam.inj heq))
    · simp only [List.Nodup, List.pairwise_flatMap]
      refine ⟨?_, ?_⟩
      · intro k _
        have hk := k.isLt
        -- Within a split, distinct left terms give disjoint rows of the product.
        refine ⟨?_, ?_⟩
        · intro fn _
          exact (terms_nodup m (n - k.val)).map (Term.app fn)
            (fun _ _ h heq => h (Term.app.inj heq).2)
        · apply (terms_nodup m k.val).imp
          intro fn fn' h t ht t' ht' heq
          obtain ⟨arg, _, rfl⟩ := List.mem_map.mp ht
          obtain ⟨arg', _, rfl⟩ := List.mem_map.mp ht'
          exact h (Term.app.inj heq).1
      · -- An application determines its split by the bit length of its left term.
        have hsplits : (List.finRange (n + 1)).Nodup := by
          simp [List.nodup_iff_eq_of_getElem_eq, Fin.ext_iff]
        apply hsplits.imp
        intro k k' h t ht t' ht' heq
        obtain ⟨fn, hf, ht⟩ := List.mem_flatMap.mp ht
        obtain ⟨fn', hf', ht'⟩ := List.mem_flatMap.mp ht'
        obtain ⟨arg, _, rfl⟩ := List.mem_map.mp ht
        obtain ⟨arg', _, rfl⟩ := List.mem_map.mp ht'
        obtain ⟨rfl, _⟩ := Term.app.inj heq
        have hlen := ((mem_terms_iff m k.val fn).mp hf).2
        have hlen' := ((mem_terms_iff m k'.val fn).mp hf').2
        exact h (Fin.ext (hlen.symm.trans hlen'))
    · intro t ht t' ht'
      obtain ⟨body, _, rfl⟩ := List.mem_map.mp ht
      obtain ⟨_, _, ht'⟩ := List.mem_flatMap.mp ht'
      obtain ⟨fn, _, ht'⟩ := List.mem_flatMap.mp ht'
      obtain ⟨arg, _, rfl⟩ := List.mem_map.mp ht'
      intro h
      cases h
    · split <;> simp
    · intro t ht t' ht'
      obtain ⟨_, rfl⟩ := (mem_variable_block m n t').mp ht'
      rcases List.mem_append.mp ht with ht | ht
      · obtain ⟨body, _, rfl⟩ := List.mem_map.mp ht
        intro h
        cases h
      · obtain ⟨_, _, ht⟩ := List.mem_flatMap.mp ht
        obtain ⟨fn, _, ht⟩ := List.mem_flatMap.mp ht
        obtain ⟨arg, _, rfl⟩ := List.mem_map.mp ht
        intro h
        cases h
termination_by n
decreasing_by all_goals omega

theorem count_succ_succ (m n : Nat) :
    count m (n + 2) = (if n < m then 1 else 0) + count (m + 1) n +
      ((List.finRange (n + 1)).map fun k => count m k.val * count m (n - k.val)).sum := by
  simp only [count, terms, List.length_append, List.length_map, List.length_flatMap,
    List.map_const', List.sum_replicate_nat]
  have h : (if n < m then [Term.var n] else []).length = (if n < m then 1 else 0) := by
    split <;> rfl
  rw [h, Nat.add_comm _ (if n < m then 1 else 0), Nat.add_assoc]

theorem wellScoped_of_length_le (m : Nat) (t : Term)
    (h : (encode t).length ≤ m + 1) : WellScoped m t := by
  induction t generalizing m with
  | var i =>
    simp [encode] at h
    simp only [WellScoped]
    omega
  | lam body ih =>
    simp [encode] at h
    exact ih (m + 1) (by omega)
  | app fn arg ihFn ihArg =>
    simp [encode] at h
    exact ⟨ihFn m (by omega), ihArg m (by omega)⟩

theorem count_eq_countAll (m n : Nat) (h : n ≤ m + 1) : count m n = countAll n := by
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (terms_nodup m n) (terms_nodup (n - 1) n)).mpr
  intro t
  rw [mem_terms_iff, mem_terms_iff]
  constructor
  · rintro ⟨_, hlen⟩
    exact ⟨wellScoped_of_length_le (n - 1) t (by omega), hlen⟩
  · rintro ⟨_, hlen⟩
    exact ⟨wellScoped_of_length_le m t (by omega), hlen⟩

theorem countAll_succ_succ (n : Nat) :
    countAll (n + 2) = 1 + countAll n +
      ((List.finRange (n + 1)).map fun k => countAll k.val * countAll (n - k.val)).sum := by
  have h : n + 2 - 1 = n + 1 := by omega
  rw [countAll, h, count_succ_succ, ite_eq_left (Nat.lt_succ_self n),
    count_eq_countAll (n + 1 + 1) n (by omega)]
  congr 2
  apply List.map_congr_left
  intro k _
  have hk := k.isLt
  rw [count_eq_countAll (n + 1) k.val (by omega),
    count_eq_countAll (n + 1) (n - k.val) (by omega)]

theorem exists_unrank_iff (m n : Nat) (t : Term) :
    (∃ rank : Fin (count m n), unrank m n rank = t) ↔
      WellScoped m t ∧ (encode t).length = n := by
  rw [← mem_terms_iff, List.mem_iff_getElem]
  exact ⟨fun ⟨⟨i, hi⟩, heq⟩ => ⟨i, hi, heq⟩, fun ⟨i, hi, heq⟩ => ⟨⟨i, hi⟩, heq⟩⟩

theorem encode_unrank_injective (m n : Nat) :
    Function.Injective (fun rank : Fin (count m n) => encode (unrank m n rank)) := by
  intro i j h
  have heq : unrank m n i = unrank m n j := by
    simpa only [decode_encode, Option.some.injEq] using congrArg decode h
  exact Fin.ext ((terms_nodup m n).eq_of_getElem_eq i.isLt j.isLt heq)

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Proofs
