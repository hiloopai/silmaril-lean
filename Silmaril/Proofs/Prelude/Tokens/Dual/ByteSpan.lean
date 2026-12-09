module

public import Silmaril.Prelude.Tokens.Dual.ByteSpan.Defs
import Silmaril.Proofs.Prelude.Tokens.Dual
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Omega

public section
namespace Silmaril.Proofs.Prelude.Tokens.Dual.ByteSpan

open Silmaril
open Proofs.Prelude.Tokens.Dual

universe u
variable {τ : Type u}

/-! ## List.prefixNatSum: recursive characterisation -/

@[simp] theorem prefixNatSum_zero {α : Type u} (weight : α → Nat) (xs : List α) :
    List.prefixNatSum weight xs 0 = 0 := by
  simp only [List.prefixNatSum.eq_1, List.take_zero, List.map_nil, List.sum_nil]

@[simp] theorem prefixNatSum_nil {α : Type u} (weight : α → Nat) (n : Nat) :
    List.prefixNatSum weight ([] : List α) n = 0 := by
  simp only [List.prefixNatSum.eq_1, List.take_nil, List.map_nil, List.sum_nil]

@[simp] theorem prefixNatSum_cons_succ {α : Type u} (weight : α → Nat) (x : α)
    (xs : List α) (n : Nat) :
    List.prefixNatSum weight (x :: xs) (n + 1) =
      weight x + List.prefixNatSum weight xs n := by
  simp only [List.prefixNatSum.eq_1, List.take_succ_cons, List.map_cons, List.sum_cons]

/-- `prefixNatSum` over a full list equals the total map-sum. -/
theorem prefixNatSum_length {α : Type u} (weight : α → Nat) (xs : List α) :
    List.prefixNatSum weight xs xs.length = (xs.map weight).sum := by
  simp only [List.prefixNatSum.eq_1, List.take_length]

/-! ## Monotonicity -/

/-- Prefix sum is monotone in the index. -/
theorem prefixNatSum_mono {α : Type u} (weight : α → Nat) (xs : List α) {m n : Nat}
    (h : m ≤ n) : List.prefixNatSum weight xs m ≤ List.prefixNatSum weight xs n := by
  induction xs generalizing m n with
  | nil => simp
  | cons x xs ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m =>
      cases n with
      | zero => exact absurd h (Nat.not_succ_le_zero m)
      | succ n =>
        simp only [prefixNatSum_cons_succ]
        exact Nat.add_le_add_left (ih (Nat.le_of_succ_le_succ h)) _

/-! ## Append decomposition -/

/-- Prefix sum on `xs ++ ys` splits at the left-boundary index. -/
theorem prefixNatSum_append {α : Type u} (weight : α → Nat) (xs ys : List α) (n : Nat) :
    List.prefixNatSum weight (xs ++ ys) n =
      if n ≤ xs.length then List.prefixNatSum weight xs n
      else (xs.map weight).sum + List.prefixNatSum weight ys (n - xs.length) := by
  induction xs generalizing n with
  | nil =>
    simp only [List.nil_append, List.length_nil, List.map_nil, List.sum_nil,
               Nat.zero_add, Nat.sub_zero, prefixNatSum_nil]
    by_cases h : n ≤ 0
    · have : n = 0 := Nat.le_zero.mp h; subst this; simp
    · simp [h]
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.cons_append, prefixNatSum_cons_succ, List.length_cons,
                 Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub, List.map_cons, List.sum_cons]
      rw [ih n]
      by_cases h : n ≤ xs.length
      · simp [h]
      · simp [h]; omega

/-- Specialisation for index = `xs.length + n`. -/
theorem prefixNatSum_append_add {α : Type u} (weight : α → Nat) (xs ys : List α) (n : Nat) :
    List.prefixNatSum weight (xs ++ ys) (xs.length + n) =
      (xs.map weight).sum + List.prefixNatSum weight ys n := by
  rw [prefixNatSum_append]
  by_cases hn : n = 0
  · subst hn; simp [prefixNatSum_length]
  · simp only [show ¬ xs.length + n ≤ xs.length from by omega, ite_false,
               Nat.add_sub_cancel_left]

/-! ## Slice difference -/

/-- For `a ≤ b ≤ xs.length`, the prefix sum difference equals the slice width sum. -/
theorem prefixNatSum_diff {α : Type u} (weight : α → Nat) (xs : List α)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ xs.length) :
    List.prefixNatSum weight xs b - List.prefixNatSum weight xs a =
      (((xs.drop a).take (b - a)).map weight).sum := by
  induction xs generalizing a b with
  | nil =>
    simp only [List.length_nil, Nat.le_zero] at hb
    have ha : a = 0 := by omega
    subst ha; subst hb
    simp only [prefixNatSum_nil, Nat.sub_self, List.drop_nil,
               List.take_zero, List.map_nil, List.sum_nil]
  | cons x xs ih =>
    cases a with
    | zero =>
      simp only [prefixNatSum_zero, List.drop_zero]
      -- Goal: prefixNatSum weight (x :: xs) b - 0 = ((x :: xs).take b).map weight |>.sum
      -- Simplify the subtraction by zero and unfold prefixNatSum
      simp only [Nat.sub_zero, List.prefixNatSum.eq_1]
    | succ a =>
      cases b with
      | zero => exact absurd hab (Nat.not_succ_le_zero a)
      | succ b =>
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hb
        have hab' : a ≤ b := Nat.le_of_succ_le_succ hab
        simp only [List.drop_succ_cons, Nat.succ_sub_succ_eq_sub, prefixNatSum_cons_succ]
        rw [← ih hab' hb]
        have hmono := prefixNatSum_mono weight xs hab'
        omega

/-! ## Specialised append helpers for `listPrefixByteSum` -/

-- Note: we use `Prod.snd` to avoid `(·.2)` elaboration failures with universe-polymorphic τ.

private theorem listPrefixByteSum_append (xs ys : List (τ × Nat)) (n : Nat) :
    listPrefixByteSum (xs ++ ys) n =
      if n ≤ xs.length then listPrefixByteSum xs n
      else (xs.map Prod.snd).sum + listPrefixByteSum ys (n - xs.length) :=
  prefixNatSum_append Prod.snd xs ys n

private theorem listPrefixByteSum_append_add (xs ys : List (τ × Nat)) (n : Nat) :
    listPrefixByteSum (xs ++ ys) (xs.length + n) =
      (xs.map Prod.snd).sum + listPrefixByteSum ys n :=
  prefixNatSum_append_add Prod.snd xs ys n

/-! ## Convenience aliases for `listPrefixByteSum` -/

theorem listPrefixByteSum_all (xs : List (τ × Nat)) :
    listPrefixByteSum xs xs.length = (xs.map Prod.snd).sum :=
  prefixNatSum_length Prod.snd xs

theorem listPrefixByteSum_mono (xs : List (τ × Nat)) {m n : Nat} (h : m ≤ n) :
    listPrefixByteSum xs m ≤ listPrefixByteSum xs n :=
  prefixNatSum_mono Prod.snd xs h

theorem listPrefixByteSum_diff (xs : List (τ × Nat)) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ xs.length) :
    listPrefixByteSum xs b - listPrefixByteSum xs a =
      (((xs.drop a).take (b - a)).map Prod.snd).sum :=
  prefixNatSum_diff Prod.snd xs hab hb

/-! ## KDTree prefix byte sum correctness -/

/-- The tree descent computes the same value as `listPrefixByteSum` for any `WellCounted` tree. -/
theorem prefixByteSum_eq_of_wc {tree : KDTree τ} (ok : tree.WellCounted) (n : Nat) :
    tree.prefixByteSum n = listPrefixByteSum tree.toList n := by
  induction tree generalizing n with
  | empty =>
    simp only [KDTree.prefixByteSum.eq_1, KDTree.toList.eq_1, prefixNatSum_nil]
  | node t b l v w r lIH rIH =>
    obtain ⟨_, _, hleft, hright⟩ := ok
    simp only [KDTree.prefixByteSum.eq_2, KDTree.toList.eq_2, tokenCount_eq_of_wc hleft]
    by_cases h : n ≤ l.toList.length
    · simp only [h, ite_true, lIH hleft]
      rw [show l.toList ++ [(v, w)] ++ r.toList = l.toList ++ ([(v, w)] ++ r.toList) from
            List.append_assoc _ _ _]
      rw [listPrefixByteSum_append]
      simp [h]
    · simp only [show ¬ n ≤ l.toList.length from h, ite_false, rIH hright]
      rw [show l.toList ++ [(v, w)] ++ r.toList = l.toList ++ ([(v, w)] ++ r.toList) from
            List.append_assoc _ _ _]
      rw [listPrefixByteSum_append]
      simp only [show ¬ n ≤ l.toList.length from h, ite_false]
      -- Rewrite the inner `[(v,w)] ++ r.toList` lookup on the RHS without touching the LHS
      have hrw : listPrefixByteSum ([(v, w)] ++ r.toList) (n - l.toList.length) =
                   w + listPrefixByteSum r.toList (n - l.toList.length - 1) := by
        have step := listPrefixByteSum_append_add [(v, w)] r.toList (n - l.toList.length - 1)
        simp only [List.length_singleton, List.map_singleton, List.sum_singleton] at step
        rwa [show 1 + (n - l.toList.length - 1) = n - l.toList.length from by omega] at step
      rw [hrw]
      -- l.byteSpan appears on the LHS; normalise to Prod.snd form
      have hbs : l.byteSpan = (l.toList.map Prod.snd).sum := by
        rw [byteSpan_eq_of_wc hleft]
      omega

/-! ## `tokenSpanToByteSpan?` properties -/

private theorem ts_toList (ts : KDTokens τ) : ts.toList = ts.val.toList := rfl

/-- Extract the defining equation when `tokenSpanToByteSpan?` succeeds. -/
private theorem byteSpan_eq_of_success {ts : KDTokens τ} {span byteSpan : Span.Absolute}
    (h : ts.tokenSpanToByteSpan? span = some byteSpan) :
    span.Fits ts.size ∧
    byteSpan = ⟨ts.val.prefixByteSum span.start,
                ts.val.prefixByteSum span.stop - ts.val.prefixByteSum span.start⟩ := by
  simp only [KDTokens.tokenSpanToByteSpan?] at h
  by_cases hfits : span.Fits ts.size
  · simp only [hfits, ite_true] at h
    exact ⟨hfits, (Option.some.inj h).symm⟩
  · simp [hfits] at h

/-- `tokenSpanToByteSpan?` returns `none` exactly when the span does not fit. -/
theorem tokenSpanToByteSpan?_eq_none_iff {ts : KDTokens τ} {span : Span.Absolute} :
    ts.tokenSpanToByteSpan? span = none ↔ ¬ span.Fits ts.size := by
  simp [KDTokens.tokenSpanToByteSpan?]

/-! ## Boundary theorems -/

/-- Byte start = prefix byte sum at the token-span start. -/
theorem tokenSpanToByteSpan?_start_eq {ts : KDTokens τ} {span byteSpan : Span.Absolute}
    (h : ts.tokenSpanToByteSpan? span = some byteSpan) :
    byteSpan.start = listPrefixByteSum ts.toList span.start := by
  obtain ⟨_, heq⟩ := byteSpan_eq_of_success h
  rw [ts_toList, heq, prefixByteSum_eq_of_wc (canonical_wc ts.property)]

/-- Byte stop = prefix byte sum at the token-span stop. -/
theorem tokenSpanToByteSpan?_stop_eq {ts : KDTokens τ} {span byteSpan : Span.Absolute}
    (h : ts.tokenSpanToByteSpan? span = some byteSpan) :
    byteSpan.stop = listPrefixByteSum ts.toList span.stop := by
  obtain ⟨_, heq⟩ := byteSpan_eq_of_success h
  simp only [ts_toList, Span.Absolute.stop, heq,
             prefixByteSum_eq_of_wc (canonical_wc ts.property)]
  have hmono := listPrefixByteSum_mono ts.val.toList (Nat.le_add_right span.start span.length)
  omega

/-! ## Range size -/

/-- The projected byte span fits within the total byte span of the sequence. -/
theorem tokenSpanToByteSpan?_fits_total {ts : KDTokens τ} {span byteSpan : Span.Absolute}
    (h : ts.tokenSpanToByteSpan? span = some byteSpan) :
    byteSpan.stop ≤ ts.val.byteSpan := by
  have hstop := tokenSpanToByteSpan?_stop_eq h
  rw [ts_toList] at hstop
  rw [hstop, byteSpan_eq_of_wc (canonical_wc ts.property), ← listPrefixByteSum_all]
  apply listPrefixByteSum_mono
  obtain ⟨hfits, _⟩ := byteSpan_eq_of_success h
  simp only [KDTokens.size, Span.Absolute.Fits, Span.Absolute.stop,
             tokenCount_eq_of_wc (canonical_wc ts.property)] at hfits
  exact hfits

/-- Byte span length = sum of token widths in the index range. -/
theorem tokenSpanToByteSpan?_length_eq {ts : KDTokens τ} {span byteSpan : Span.Absolute}
    (h : ts.tokenSpanToByteSpan? span = some byteSpan) :
    byteSpan.length =
      (((ts.toList.drop span.start).take span.length).map Prod.snd).sum := by
  obtain ⟨hfits, heq⟩ := byteSpan_eq_of_success h
  have hb : span.stop ≤ ts.val.toList.length := by
    simp only [KDTokens.size, Span.Absolute.Fits, Span.Absolute.stop,
               tokenCount_eq_of_wc (canonical_wc ts.property)] at hfits
    exact hfits
  -- Extract byteSpan.length explicitly to avoid a struct-projection rewrite issue
  have hlen : byteSpan.length =
      ts.val.prefixByteSum span.stop - ts.val.prefixByteSum span.start := by
    rw [heq]  -- replaces byteSpan with the struct; .length reduces by rfl
  rw [hlen, ts_toList,
      prefixByteSum_eq_of_wc (canonical_wc ts.property),
      prefixByteSum_eq_of_wc (canonical_wc ts.property)]
  -- Goal: lps span.stop - lps span.start = (drop/take/map Prod.snd).sum
  simp only [Span.Absolute.stop]
  rw [listPrefixByteSum_diff ts.val.toList (Nat.le_add_right span.start span.length) hb]
  simp [Nat.add_sub_cancel_left]

/-! ## Composition theorem -/

/-- Adjacent token spans compose: the byte projections are contiguous and together form the
projection of the combined span. -/
theorem tokenSpanToByteSpan?_compose {ts : KDTokens τ} {a m n : Nat}
    (hfitAB : (⟨a, m + n⟩ : Span.Absolute).Fits ts.size) :
    ∃ (ba bb : Span.Absolute),
      ts.tokenSpanToByteSpan? ⟨a, m⟩ = some ba ∧
      ts.tokenSpanToByteSpan? ⟨a + m, n⟩ = some bb ∧
      ba.stop = bb.start ∧
      ts.tokenSpanToByteSpan? ⟨a, m + n⟩ = some ⟨ba.start, ba.length + bb.length⟩ := by
  have hfitA : (⟨a, m⟩ : Span.Absolute).Fits ts.size := by
    simp [Span.Absolute.Fits, Span.Absolute.stop] at *; omega
  have hfitB : (⟨a + m, n⟩ : Span.Absolute).Fits ts.size := by
    simp [Span.Absolute.Fits, Span.Absolute.stop] at *; omega
  simp only [KDTokens.tokenSpanToByteSpan?, hfitA, hfitB, hfitAB, ite_true,
             Span.Absolute.stop]
  have h1 : ts.val.prefixByteSum a ≤ ts.val.prefixByteSum (a + m) := by
    rw [prefixByteSum_eq_of_wc (canonical_wc ts.property),
        prefixByteSum_eq_of_wc (canonical_wc ts.property)]
    exact listPrefixByteSum_mono _ (Nat.le_add_right a m)
  have h2 : ts.val.prefixByteSum (a + m) ≤ ts.val.prefixByteSum (a + (m + n)) := by
    rw [prefixByteSum_eq_of_wc (canonical_wc ts.property),
        prefixByteSum_eq_of_wc (canonical_wc ts.property)]
    exact listPrefixByteSum_mono _ (by omega)
  -- `a + (m + n)` (from combined stop) vs `a + m + n` (from bb stop) are different atoms;
  -- bridge them with an explicit congruence lemma for omega
  have hassoc : ts.val.prefixByteSum (a + (m + n)) = ts.val.prefixByteSum (a + m + n) := by
    congr 1; omega
  refine ⟨_, _, rfl, rfl, ?_, ?_⟩
  · -- ba.stop = bb.start
    --   ba = ⟨pf a, pf (a+m) - pf a⟩, so ba.stop = pf a + (pf (a+m) - pf a)
    --   bb.start = pf (a+m)
    show ts.val.prefixByteSum a + (ts.val.prefixByteSum (a + m) - ts.val.prefixByteSum a) =
         ts.val.prefixByteSum (a + m)
    omega
  · -- Combined span: ts.tokenSpanToByteSpan? ⟨a, m + n⟩ = some ⟨ba.start, ba.length + bb.length⟩
    -- The goal has struct projections {ba}.start etc.; dsimp reduces them
    dsimp only
    congr 2
    omega

/-! ## Denotational commutation with `toList` slice -/

/-- The byte length equals the byte span of the denotational slice. -/
theorem tokenSpanToByteSpan?_byteSpan_eq_slice {ts : KDTokens τ} {span byteSpan : Span.Absolute}
    (h : ts.tokenSpanToByteSpan? span = some byteSpan) :
    byteSpan.length =
      (((ts.toList.drop span.start).take span.length).map Prod.snd).sum :=
  tokenSpanToByteSpan?_length_eq h

/-! ## Byte membership agrees with `getByByte?` -/

/-- For any byte offset within the projected byte span, `getByByte?` returns a value. -/
theorem tokenSpanToByteSpan?_byteIn_ne_none {ts : KDTokens τ} {span byteSpan : Span.Absolute}
    (h : ts.tokenSpanToByteSpan? span = some byteSpan)
    {byteOffset : Nat}
    (_hlo : byteSpan.start ≤ byteOffset) (hhi : byteOffset < byteSpan.stop) :
    ts.val.getByByte? byteOffset ≠ none := by
  intro heq
  rw [getByByte?_eq_of_wc (canonical_wc ts.property)] at heq
  -- Establish byteOffset < total byte span
  have hlt : byteOffset < (ts.val.toList.map Prod.snd).sum := by
    have htot := tokenSpanToByteSpan?_fits_total h
    -- htot : byteSpan.stop ≤ ts.val.byteSpan
    -- byteSpan.stop uses listPrefixByteSum via (·.2) form; normalise
    rw [byteSpan_eq_of_wc (canonical_wc ts.property)] at htot
    -- htot : byteSpan.stop ≤ (ts.val.toList.map (·.2)).sum
    -- (·.2) = Prod.snd by eta (rfl); so the sums are equal
    have : (ts.val.toList.map (fun x : τ × Nat => x.snd)).sum = (ts.val.toList.map Prod.snd).sum := rfl
    simp only [this] at htot ⊢
    exact Nat.lt_of_lt_of_le hhi htot
  obtain ⟨p, hp⟩ := listGetByByte?_some_of_lt ts.val.toList byteOffset hlt
  simp [hp] at heq

end Silmaril.Proofs.Prelude.Tokens.Dual.ByteSpan
