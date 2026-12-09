module

public import Silmaril.Wasm.Wax.Full.Decompile.Names.Alloc.Defs
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Subperm

@[expose] public section

/-! # Proofs for identifier allocation

The key fact is that `freshen` always finds a free name. The suffixes `c_2, …, c_{L+2}`
are pairwise distinct (decimal notation is injective), so they cannot all be among `L`
taken names. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Names.Alloc

open Silmaril.Wasm.Wax.Full.Decompile.Names

/-! ## Suffixes -/

theorem toString_injective {a b : Nat} (h : toString a = toString b) : a = b := by
  have h' := congrArg String.toList h
  simp only [toString, Nat.toList_repr] at h'
  rw [← Nat.ofDigitChars_ten_toDigits (n := a), ← Nat.ofDigitChars_ten_toDigits (n := b), h']

theorem suffixed_injective {c : String} {a b : Nat} (h : suffixed c a = suffixed c b) : a = b := by
  apply toString_injective
  have h' := congrArg String.toList h
  simp only [suffixed, String.toList_append] at h'
  exact String.toList_inj.mp (List.append_cancel_left h')

theorem nodup_suffixes (c : String) (s n : Nat) :
    ((List.range' s n).map (suffixed c)).Nodup :=
  (List.nodup_range' (s := s) (n := n)).map (fun _ _ h => suffixed_injective h)

/-! ## `freshen` -/

theorem freshen_not_mem (c : String) (taken : List String) : freshen c taken ∉ taken := by
  unfold freshen
  split
  · split
    · rename_i n hn
      have := List.find?_some hn
      simpa using this
    · rename_i hnone
      exfalso
      have hall : ∀ n ∈ List.range' 2 (taken.length + 1), suffixed c n ∈ taken := by
        intro n hn
        have := List.find?_eq_none.mp hnone n hn
        simpa using this
      have hsub : (List.range' 2 (taken.length + 1)).map (suffixed c) ⊆ taken := by
        intro x hx
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
        exact hall n hn
      have := ((nodup_suffixes c 2 (taken.length + 1)).subperm hsub).length_le
      simp at this
      omega
  · assumption

theorem freshen_eq_of_not_mem {c : String} {taken : List String} (h : c ∉ taken) :
    freshen c taken = c := by
  simp [freshen, h]

theorem freshen_valid (P : Policy) {c : String} (taken : List String) (h : P.valid c = true) :
    P.valid (freshen c taken) = true := by
  unfold freshen
  split
  · split
    · exact P.valid_suffix _ _ h
    · exact P.valid_suffix _ _ h
  · exact h

/-! ## `allocate` -/

theorem length_allocate (taken cs : List String) : (allocate taken cs).length = cs.length := by
  induction cs generalizing taken with
  | nil => rfl
  | cons c cs ih => simp [allocate, ih]

theorem allocate_disjoint (taken cs : List String) :
    ∀ n ∈ allocate taken cs, n ∉ taken := by
  induction cs generalizing taken with
  | nil => simp [allocate]
  | cons c cs ih =>
    intro n hn
    simp only [allocate, List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact freshen_not_mem c taken
    · have := ih _ n hn
      simp only [List.mem_cons, not_or] at this
      exact this.2

theorem allocate_nodup (taken cs : List String) : (allocate taken cs).Nodup := by
  induction cs generalizing taken with
  | nil => exact List.nodup_nil
  | cons c cs ih =>
    simp only [allocate]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, ih _⟩
    have := allocate_disjoint _ cs _ hm
    simp at this

theorem allocate_valid (P : Policy) (taken cs : List String) (h : ∀ c ∈ cs, P.valid c = true) :
    ∀ n ∈ allocate taken cs, P.valid n = true := by
  induction cs generalizing taken with
  | nil => simp [allocate]
  | cons c cs ih =>
    intro n hn
    simp only [allocate, List.mem_cons] at hn
    rcases hn with rfl | hn
    · exact freshen_valid P _ (h c (by simp))
    · exact ih _ (fun c hc => h c (by simp [hc])) n hn

/-- A candidate that is free when its turn comes is kept exactly. -/
theorem allocate_getElem_of_fresh (taken cs : List String) (i : Nat) (hi : i < cs.length)
    (hfree : cs[i] ∉ taken ++ (allocate taken cs).take i) :
    (allocate taken cs)[i]'(by rw [length_allocate]; exact hi) = cs[i] := by
  induction cs generalizing taken i with
  | nil => simp at hi
  | cons c cs ih =>
    cases i with
    | zero =>
      simp only [allocate, List.getElem_cons_zero]
      apply freshen_eq_of_not_mem
      simpa using hfree
    | succ i =>
      simp only [allocate, List.getElem_cons_succ]
      apply ih
      intro hm
      apply hfree
      simp only [List.mem_append, List.mem_cons, allocate, List.take_succ_cons] at hm ⊢
      simp only [List.getElem_cons_succ] at hm ⊢
      tauto

/-! ## `candidate` and `assign` -/

theorem candidate_valid (P : Policy) (k : Kind) {d : String} (hd : P.valid d = true)
    (r : Request) : P.valid (candidate P k d r) = true := by
  have hx : P.valid (candidate.fromExports P k d r) = true := by
    unfold candidate.fromExports
    split
    · split
      · rename_i h; simp only [Bool.and_eq_true] at h; exact h.1
      · exact hd
    · exact hd
  unfold candidate
  split
  · split
    · assumption
    · exact hx
  · exact hx

theorem assign_nodup (P : Policy) (k : Kind) (avoid : List String) (d : String)
    (reqs : List Request) : (assign P k avoid d reqs).Nodup :=
  allocate_nodup _ _

theorem assign_fresh (P : Policy) (k : Kind) (avoid : List String) (d : String)
    (reqs : List Request) : ∀ n ∈ assign P k avoid d reqs, n ∉ k.reserved ∧ n ∉ avoid := by
  intro n hn
  have := allocate_disjoint _ _ n hn
  simpa [not_or] using this

theorem assign_valid (P : Policy) (k : Kind) (avoid : List String) {d : String}
    (hd : P.valid d = true) (reqs : List Request) :
    ∀ n ∈ assign P k avoid d reqs, P.valid n = true :=
  allocate_valid P _ _ (by
    intro c hc
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hc
    exact candidate_valid P k hd r)

/-! ## Recovering indices -/

theorem indexOf?_getElem {names : List String} (h : names.Nodup) (i : Nat)
    (hi : i < names.length) : indexOf? names names[i] = some i := by
  simp [indexOf?, List.getElem_mem, h.idxOf_getElem]

theorem getElem?_of_indexOf? {names : List String} {s : String} {i : Nat}
    (h : indexOf? names s = some i) : names[i]? = some s := by
  unfold indexOf? at h
  split at h
  · rename_i hm
    cases h
    exact List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_of_mem hm, List.getElem_idxOf _⟩
  · cases h

/-! ## Labels -/

theorem push_fresh (P : Policy) (st : LabelStack) (src : Option String) :
    (st.push P src).1 ∉ st :=
  freshen_not_mem _ _

theorem push_nodup (P : Policy) {st : LabelStack} (h : st.Nodup) (src : Option String) :
    (st.push P src).2.Nodup :=
  List.nodup_cons.mpr ⟨freshen_not_mem _ _, h⟩

theorem sanitize_valid (P : Policy) {s r : String} (h : sanitize P s = some r) :
    P.valid r = true := by
  unfold sanitize at h
  split at h
  · cases h; assumption
  · exact (Option.filter_eq_some_iff.mp h).2

theorem push_valid (P : Policy) (hl : P.valid "l" = true) (st : LabelStack)
    (src : Option String) : P.valid (st.push P src).1 = true := by
  apply freshen_valid
  cases h : src.bind (sanitize P) with
  | none => simpa using hl
  | some r => simpa using sanitize_valid P (Option.bind_eq_some_iff.mp h).choose_spec.2

/-! ## The ASCII policy -/

theorem asciiIdChar_of_digit {c : Char} (h : c.isDigit = true) : asciiIdChar c = true := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [asciiIdChar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact Or.inl (Or.inl (Or.inr ⟨h.1, h.2⟩))

theorem asciiValidChars_append {l m : List Char} (hl : asciiValidChars l = true)
    (hm : ∀ c ∈ m, asciiIdChar c = true) : asciiValidChars (l ++ m) = true := by
  cases l with
  | nil => simp [asciiValidChars] at hl
  | cons c rest =>
    simp only [asciiValidChars, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      List.cons_append, Bool.not_eq_true', beq_iff_eq] at hl ⊢
    obtain ⟨hc, hr⟩ := hl
    refine ⟨?_, fun x hx => ?_⟩
    · rcases hc with hc | ⟨hu, hne⟩
      · exact Or.inl hc
      · exact Or.inr ⟨hu, by simp [hne]⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hr x hx
      · exact hm x hx

theorem asciiValid_suffix (s : String) (n : Nat)
    (h : asciiValidChars s.toList = true) :
    asciiValidChars (s ++ "_" ++ toString n).toList = true := by
  have hdig : ∀ c ∈ (toString n).toList, asciiIdChar c = true := by
    intro c hc
    simp only [toString, Nat.toList_repr] at hc
    exact asciiIdChar_of_digit (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
  simp only [String.toList_append, List.append_assoc]
  apply asciiValidChars_append h
  intro c hc
  simp only [List.mem_append] at hc
  rcases hc with hc | hc
  · simp at hc; subst hc; rfl
  · exact hdig c hc

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Names.Alloc
