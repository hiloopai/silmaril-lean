module

public import Silmaril.Formats.Mtc.Defs

/-! Hash inputs, subtree geometry and the Merkle Tree Hash. -/

public section

set_option autoImplicit false

namespace Silmaril.Proofs.Formats.Mtc

open Silmaril.Formats.Mtc

/-! ## Domain separation -/

theorem emptyInput_ne_leafInput (entry : Bytes) : emptyInput ≠ leafInput entry := by
  simp [emptyInput, leafInput]

theorem emptyInput_ne_nodeInput (left right : Digest) : emptyInput ≠ nodeInput left right := by
  simp [emptyInput, nodeInput]

theorem leafInput_ne_nodeInput (entry : Bytes) (left right : Digest) :
    leafInput entry ≠ nodeInput left right := by
  simp [leafInput, nodeInput]

theorem leafInput_inj {a b : Bytes} : leafInput a = leafInput b ↔ a = b := by
  simp [leafInput]

theorem nodeInput_inj {left right left' right' : Digest} :
    nodeInput left right = nodeInput left' right' ↔ left = left' ∧ right = right' := by
  constructor
  · intro same
    simp only [nodeInput, List.cons.injEq, true_and] at same
    have parts := List.append_inj same (by simp)
    exact ⟨Vector.toList_inj.mp parts.1, Vector.toList_inj.mp parts.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem eq_or_collision {H : HashFn} {a b : Bytes} (same : H a = H b) :
    a = b ∨ HashCollision H := by
  by_cases inputs : a = b
  · exact .inl inputs
  · exact .inr ⟨a, b, inputs, same⟩

theorem collision_of_ne {H : HashFn} {a b : Bytes} (same : H a = H b) (differ : a ≠ b) :
    HashCollision H := ⟨a, b, differ, same⟩

theorem hashNode_eq_or_collision {H : HashFn} {left right left' right' : Digest}
    (same : hashNode H left right = hashNode H left' right') :
    (left = left' ∧ right = right') ∨ HashCollision H :=
  (eq_or_collision (a := nodeInput left right) (b := nodeInput left' right') same).imp_left
    nodeInput_inj.mp

theorem hashLeaf_eq_or_collision {H : HashFn} {a b : Bytes}
    (same : hashLeaf H a = hashLeaf H b) : a = b ∨ HashCollision H :=
  (eq_or_collision (a := leafInput a) (b := leafInput b) same).imp_left leafInput_inj.mp

/-! ## Powers of two -/

theorem pow_dvd_pow_of_le {a b : Nat} (le : 2 ^ a ≤ 2 ^ b) : 2 ^ a ∣ 2 ^ b :=
  Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by decide)).mp le)

theorem pow_ge_double_of_lt {a b : Nat} (lt : 2 ^ b < 2 ^ a) : 2 * 2 ^ b ≤ 2 ^ a := by
  have : b < a := (Nat.pow_lt_pow_iff_right (by decide)).mp lt
  rw [← Nat.pow_succ']
  exact Nat.pow_le_pow_right (by decide) this

theorem add_le_of_dvd_of_lt {d lo k : Nat} (dlo : d ∣ lo) (dk : d ∣ k) (lt : lo < k) :
    lo + d ≤ k := by
  obtain ⟨a, rfl⟩ := dlo
  obtain ⟨b, rfl⟩ := dk
  have : a < b := Nat.lt_of_mul_lt_mul_left lt
  have : d * (a + 1) ≤ d * b := Nat.mul_le_mul_left d this
  rw [Nat.mul_add, Nat.mul_one] at this
  exact this

theorem splitPoint_pow (n : Nat) : splitPoint n = 2 ^ (n - 1).log2 := rfl

theorem splitPoint_pos (n : Nat) : 0 < splitPoint n := Nat.two_pow_pos _

theorem splitPoint_spec {n : Nat} (two : 2 ≤ n) : splitPoint n < n ∧ n ≤ 2 * splitPoint n := by
  have below := Nat.log2_self_le (n := n - 1) (by omega)
  have above := Nat.lt_log2_self (n := n - 1)
  simp only [splitPoint, Nat.pow_succ] at *
  omega

/-- Every size between the split point and `n` has the same split point. -/
theorem splitPoint_eq {n m : Nat} (two : 2 ≤ n) (above : splitPoint n < m) (le : m ≤ n) :
    splitPoint m = splitPoint n := by
  have spec := splitPoint_spec two
  unfold splitPoint at *
  congr 1
  rw [Nat.log2_eq_iff (by omega)]
  have := Nat.lt_log2_self (n := n - 1)
  omega

theorem ceilPow2_spec (m : Nat) : ∃ e, ceilPow2 m = 2 ^ e ∧ m ≤ 2 ^ e := by
  unfold ceilPow2
  split
  · exact ⟨0, rfl, by simpa⟩
  · refine ⟨_, rfl, ?_⟩
    have := Nat.lt_log2_self (n := m - 1)
    omega

theorem ceilPow2_le_pow {m j : Nat} (le : m ≤ 2 ^ j) : ceilPow2 m ≤ 2 ^ j := by
  unfold ceilPow2
  split
  · exact Nat.one_le_two_pow
  · apply Nat.pow_le_pow_right (by decide)
    have := (Nat.log2_lt (n := m - 1) (k := j) (by omega)).mpr (by omega)
    omega

theorem ceilPow2_mono {m m' : Nat} (le : m ≤ m') : ceilPow2 m ≤ ceilPow2 m' := by
  obtain ⟨e, eq, above⟩ := ceilPow2_spec m'
  rw [eq]
  exact ceilPow2_le_pow (Nat.le_trans le above)

theorem ceilPow2_two_pow (j : Nat) : ceilPow2 (2 ^ j) = 2 ^ j := by
  cases j with
  | zero => rfl
  | succ j =>
    have : 2 ≤ 2 ^ (j + 1) := by
      rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := j); omega
    unfold ceilPow2
    split
    · omega
    congr 1
    rw [Nat.succ_inj, Nat.log2_eq_iff (by omega)]
    rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := j); omega

theorem ceilPow2_of_two_le {m : Nat} (two : 2 ≤ m) : ceilPow2 m = 2 * splitPoint m := by
  unfold ceilPow2 splitPoint
  split
  · omega
  · rw [Nat.pow_succ, Nat.mul_comm]

/-! ## Subtrees -/

theorem isFull_iff (sub : Subtree) :
    sub.IsFull ↔ ∃ level, sub.size = 2 ^ level ∧ 2 ^ level ∣ sub.start := by
  constructor
  · rintro ⟨⟨_, aligned⟩, full⟩
    obtain ⟨e, eq, _⟩ := ceilPow2_spec sub.size
    refine ⟨e, by omega, ?_⟩
    rw [← eq]
    exact Nat.dvd_of_mod_eq_zero aligned
  · rintro ⟨level, size, dvd⟩
    have := Nat.two_pow_pos level
    have full : ceilPow2 sub.size = sub.size := by rw [size, ceilPow2_two_pow]
    refine ⟨⟨?_, ?_⟩, full⟩
    · simp only [Subtree.size] at size; omega
    · rw [full, size]; exact Nat.mod_eq_zero_of_dvd dvd

theorem valid_zero {stop : Nat} (pos : 0 < stop) : (⟨0, stop⟩ : Subtree).Valid :=
  ⟨pos, Nat.zero_mod _⟩

theorem split_spec {sub : Subtree} (two : 2 ≤ sub.size) :
    sub.split.1.start = sub.start ∧ sub.split.1.stop = sub.split.2.start ∧
      sub.split.2.stop = sub.stop ∧ 0 < sub.split.1.size ∧ sub.split.1.size < sub.size ∧
      0 < sub.split.2.size ∧ sub.split.2.size < sub.size := by
  have := splitPoint_spec two
  have := splitPoint_pos sub.size
  simp only [Subtree.split, Subtree.size] at *
  refine ⟨trivial, trivial, trivial, ?_, ?_, ?_, ?_⟩ <;> omega

theorem split_left_isFull {sub : Subtree} (valid : sub.Valid) (two : 2 ≤ sub.size) :
    sub.split.1.IsFull := by
  rw [isFull_iff]
  refine ⟨(sub.size - 1).log2, by simp [Subtree.split, Subtree.size, splitPoint], ?_⟩
  have aligned := Nat.dvd_of_mod_eq_zero valid.2
  rw [ceilPow2_of_two_le two] at aligned
  exact Nat.dvd_trans (Nat.dvd_mul_left _ 2) aligned

theorem split_right_valid {sub : Subtree} (valid : sub.Valid) (two : 2 ≤ sub.size) :
    sub.split.2.Valid := by
  have spec := splitPoint_spec two
  have aligned := Nat.dvd_of_mod_eq_zero valid.2
  rw [ceilPow2_of_two_le two] at aligned
  have size : sub.split.2.size = sub.size - splitPoint sub.size := by
    simp only [Subtree.split, Subtree.size]; omega
  refine ⟨by simp only [Subtree.split, Subtree.size] at *; omega, ?_⟩
  apply Nat.mod_eq_zero_of_dvd
  obtain ⟨e, eq, _⟩ := ceilPow2_spec sub.split.2.size
  have le : ceilPow2 sub.split.2.size ≤ splitPoint sub.size :=
    ceilPow2_le_pow (by rw [size, splitPoint_pow] at *; omega)
  have dk : ceilPow2 sub.split.2.size ∣ splitPoint sub.size := by
    rw [eq, splitPoint_pow] at *; exact pow_dvd_pow_of_le le
  show _ ∣ sub.start + splitPoint sub.size
  exact Nat.dvd_add (Nat.dvd_trans dk (Nat.dvd_trans (Nat.dvd_mul_left _ 2) aligned)) dk

/-! ## The Merkle Tree Hash -/

theorem mthFuel_succ_cons_cons (H : HashFn) (fuel : Nat) (a b : Bytes) (rest : List Bytes) :
    mthFuel H (fuel + 1) (a :: b :: rest) =
      hashNode H (mthFuel H fuel ((a :: b :: rest).take (splitPoint (rest.length + 2))))
        (mthFuel H fuel ((a :: b :: rest).drop (splitPoint (rest.length + 2)))) := rfl

theorem mthFuel_eq : ∀ (H : HashFn) (fuel fuel' : Nat) (entries : List Bytes),
    entries.length ≤ fuel → entries.length ≤ fuel' →
      mthFuel H fuel entries = mthFuel H fuel' entries
  | _, _, _, [], _, _ => by simp [mthFuel]
  | _, _, _, [_], _, _ => by simp [mthFuel]
  | _, 0, _, _ :: _ :: _, short, _ => by simp at short
  | _, _ + 1, 0, _ :: _ :: _, _, short => by simp at short
  | H, fuel + 1, fuel' + 1, a :: b :: rest, enough, enough' => by
    have spec := splitPoint_spec (n := rest.length + 2) (by omega)
    simp only [List.length_cons] at enough enough'
    rw [mthFuel_succ_cons_cons, mthFuel_succ_cons_cons]
    congr 1 <;> apply mthFuel_eq <;> simp <;> omega

theorem mth_nil (H : HashFn) : mth H [] = hashEmpty H := rfl

theorem mth_singleton (H : HashFn) (entry : Bytes) : mth H [entry] = hashLeaf H entry := rfl

theorem mth_split (H : HashFn) {entries : List Bytes} (two : 2 ≤ entries.length) :
    mth H entries = hashNode H (mth H (entries.take (splitPoint entries.length)))
      (mth H (entries.drop (splitPoint entries.length))) := by
  match entries, two with
  | a :: b :: rest, _ =>
    have spec := splitPoint_spec (n := rest.length + 2) (by omega)
    show mthFuel H (rest.length + 1 + 1) _ = _
    rw [mthFuel_succ_cons_cons]
    simp only [List.length_cons] at *
    congr 1 <;> apply mthFuel_eq <;> simp <;> omega

/-- The input whose hash is `mth H entries`. -/
def mthInput (H : HashFn) (entries : List Bytes) : Bytes :=
  match entries with
  | [] => emptyInput
  | [entry] => leafInput entry
  | _ :: _ :: _ =>
    nodeInput (mth H (entries.take (splitPoint entries.length)))
      (mth H (entries.drop (splitPoint entries.length)))

theorem mth_eq_hash (H : HashFn) (entries : List Bytes) : mth H entries = H (mthInput H entries) := by
  match entries with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => rw [mth_split H (by simp)]; rfl

/-- The Merkle Tree Hash is collision resistant relative to `H`. -/
theorem mth_eq_or_collision (H : HashFn) :
    ∀ (fuel : Nat) (xs ys : List Bytes), xs.length ≤ fuel → ys.length ≤ fuel →
      mth H xs = mth H ys → xs = ys ∨ HashCollision H := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs ys hx hy _
    simp at hx hy; simp [hx, hy]
  | succ fuel ih =>
    intro xs ys hx hy same
    rw [mth_eq_hash, mth_eq_hash] at same
    rcases eq_or_collision same with inputs | collision
    · match xs, ys, inputs with
      | [], [], _ => exact .inl rfl
      | [], [_], inputs => exact absurd inputs (emptyInput_ne_leafInput _)
      | [], _ :: _ :: _, inputs => exact absurd inputs (emptyInput_ne_nodeInput _ _)
      | [_], [], inputs => exact absurd inputs.symm (emptyInput_ne_leafInput _)
      | [_], [_], inputs => exact .inl (by simpa [mthInput, leafInput_inj] using inputs)
      | [_], _ :: _ :: _, inputs => exact absurd inputs (leafInput_ne_nodeInput _ _ _)
      | _ :: _ :: _, [], inputs => exact absurd inputs.symm (emptyInput_ne_nodeInput _ _)
      | _ :: _ :: _, [_], inputs => exact absurd inputs.symm (leafInput_ne_nodeInput _ _ _)
      | a :: b :: xs, c :: d :: ys, inputs =>
        simp only [mthInput, nodeInput_inj] at inputs
        have kx := splitPoint_spec (n := (a :: b :: xs).length) (by simp)
        have ky := splitPoint_spec (n := (c :: d :: ys).length) (by simp)
        simp only [List.length_cons] at hx hy kx ky
        rcases ih _ _ (by simp; omega) (by simp; omega) inputs.1 with left | collision
        · rcases ih _ _ (by simp; omega) (by simp; omega) inputs.2 with right | collision
          · left
            rw [← List.take_append_drop (splitPoint (xs.length + 2)) (a :: b :: xs),
              ← List.take_append_drop (splitPoint (ys.length + 2)) (c :: d :: ys)]
            simp only [List.length_cons] at left right
            rw [left, right]
          · exact .inr collision
        · exact .inr collision
    · exact .inr collision

/-! ## Windows -/

/-- `D[lo:hi]` of a window. -/
@[expose] def seg (entries : List Bytes) (lo hi : Nat) : List Bytes := (entries.drop lo).take (hi - lo)

theorem seg_root (entries : List Bytes) : seg entries 0 entries.length = entries := by
  simp [seg]

theorem seg_left {entries : List Bytes} {lo hi k : Nat} (le : hi ≤ k) :
    seg (entries.take k) lo hi = seg entries lo hi := by
  simp only [seg, List.drop_take, List.take_take]
  congr 1; omega

theorem seg_right {entries : List Bytes} {lo hi k : Nat} (le : k ≤ lo) :
    seg (entries.drop k) (lo - k) (hi - k) = seg entries lo hi := by
  simp only [seg, List.drop_drop]
  rw [show k + (lo - k) = lo by omega, show hi - k - (lo - k) = hi - lo by omega]

theorem seg_single {entries : List Bytes} {index : Nat} {entry : Bytes}
    (found : entries[index]? = some entry) : seg entries index (index + 1) = [entry] := by
  have lt : index < entries.length := by
    rcases Nat.lt_or_ge index entries.length with lt | ge
    · exact lt
    · simp [List.getElem?_eq_none ge] at found
  rw [List.getElem?_eq_getElem lt, Option.some.injEq] at found
  simp [seg, List.drop_eq_getElem_cons lt, found]

theorem window_length {entries : List Bytes} {sub : Subtree} (fits : sub.stop ≤ entries.length) :
    (window entries sub).length = sub.size := by
  simp only [window, Subtree.size, List.length_take, List.length_drop]; omega

theorem seg_window {entries : List Bytes} {inner outer : Subtree} (within : inner.Within outer)
    (le : inner.start ≤ inner.stop) :
    seg (window entries outer) (inner.start - outer.start) (inner.stop - outer.start) =
      window entries inner := by
  obtain ⟨lo, hi⟩ := within
  simp only [seg, window, Subtree.size, List.drop_take, List.drop_drop, List.take_take]
  congr 2 <;> omega

/-- When `k < hi ≤ n` for the split point `k` of `n`, `MTH(D[0:hi])` splits at `k` too. -/
theorem mth_take_split (H : HashFn) {entries : List Bytes} {hi : Nat}
    (two : 2 ≤ entries.length) (above : splitPoint entries.length < hi)
    (le : hi ≤ entries.length) :
    mth H (entries.take hi) =
      hashNode H (mth H (entries.take (splitPoint entries.length)))
        (mth H ((entries.drop (splitPoint entries.length)).take (hi - splitPoint entries.length))) := by
  have length : (entries.take hi).length = hi := by simp; omega
  have pos := splitPoint_pos entries.length
  rw [mth_split H (by omega), length, splitPoint_eq two above le, List.take_take, List.drop_take]
  congr 3; omega

theorem subtreeHash_split (H : HashFn) {entries : List Bytes} {sub : Subtree}
    (two : 2 ≤ sub.size) (fits : sub.stop ≤ entries.length) :
    subtreeHash H entries sub =
      hashNode H (subtreeHash H entries sub.split.1) (subtreeHash H entries sub.split.2) := by
  have spec := splitPoint_spec two
  have length := window_length (entries := entries) (sub := sub) fits
  unfold subtreeHash
  rw [mth_split H (by omega), length]
  simp only [window, Subtree.split, Subtree.size, List.take_take, List.drop_take, List.drop_drop]
  simp only [Subtree.size] at spec
  congr 3 <;> omega

/-! ## Nodes -/

/-- `[lo, hi)` is a node of the tree of `n` entries. -/
inductive IsNode : Nat → Nat → Nat → Prop
  | root (n : Nat) : IsNode n 0 n
  | left {n lo hi : Nat} : 2 ≤ n → hi ≤ splitPoint n → IsNode (splitPoint n) lo hi → IsNode n lo hi
  | right {n lo hi : Nat} : 2 ≤ n → splitPoint n ≤ lo →
      IsNode (n - splitPoint n) (lo - splitPoint n) (hi - splitPoint n) → IsNode n lo hi

/-- A subtree that is full, or that ends with the tree, is a node of it. -/
theorem isNode_of_aligned : ∀ (n lo hi e : Nat), lo < hi → hi ≤ n → hi - lo ≤ 2 ^ e →
    2 ^ e ∣ lo → (hi - lo = 2 ^ e ∨ hi = n) → IsNode n lo hi := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro lo hi e lt le size aligned shape
  by_cases root : lo = 0 ∧ hi = n
  · obtain ⟨rfl, rfl⟩ := root; exact .root _
  have two : 2 ≤ n := by omega
  obtain ⟨below, double⟩ := splitPoint_spec two
  have pos := splitPoint_pos n
  have kpow := splitPoint_pow n
  by_cases left : hi ≤ splitPoint n
  · exact .left two left (ih _ below lo hi e lt left size aligned (by omega))
  by_cases right : splitPoint n ≤ lo
  · have small : 2 ^ e ≤ splitPoint n := by
      rcases Nat.lt_or_ge (splitPoint n) (2 ^ e) with big | small
      · have := pow_ge_double_of_lt (kpow ▸ big)
        rw [← kpow] at this
        have := Nat.eq_zero_of_dvd_of_lt aligned (by omega)
        omega
      · exact small
    have dk : 2 ^ e ∣ splitPoint n := kpow ▸ pow_dvd_pow_of_le (kpow ▸ small)
    exact .right two right (ih _ (by omega) _ _ e (by omega) (by omega) (by omega)
      (Nat.dvd_sub aligned dk) (by omega))
  · exfalso
    rcases Nat.lt_or_ge (splitPoint n) (2 ^ e) with big | small
    · have := pow_ge_double_of_lt (kpow ▸ big)
      rw [← kpow] at this
      have := Nat.eq_zero_of_dvd_of_lt aligned (by omega)
      omega
    · have dk : 2 ^ e ∣ splitPoint n := kpow ▸ pow_dvd_pow_of_le (kpow ▸ small)
      have := add_le_of_dvd_of_lt aligned dk (by omega)
      omega

/-- In a valid subtree, a split never falls strictly inside `[lo, hi)` unless `lo = 0`. -/
theorem straddle_start {n lo hi : Nat} (two : 2 ≤ n)
    (aligned : ceilPow2 (hi - lo) ∣ lo) (lt : lo < splitPoint n) (gt : splitPoint n < hi) :
    lo = 0 := by
  obtain ⟨e, eq, size⟩ := ceilPow2_spec (hi - lo)
  rw [eq] at aligned
  have kpow := splitPoint_pow n
  have := splitPoint_spec two
  rcases Nat.lt_or_ge (splitPoint n) (2 ^ e) with big | small
  · have := pow_ge_double_of_lt (kpow ▸ big)
    rw [← kpow] at this
    exact Nat.eq_zero_of_dvd_of_lt aligned (by omega)
  · have dk : 2 ^ e ∣ splitPoint n := kpow ▸ pow_dvd_pow_of_le (kpow ▸ small)
    have := add_le_of_dvd_of_lt aligned dk lt
    omega

/-- Alignment survives moving into the right child. -/
theorem aligned_right {n lo hi : Nat} (two : 2 ≤ n) (hin : hi ≤ n) (lt : lo < hi)
    (aligned : ceilPow2 (hi - lo) ∣ lo) (right : splitPoint n ≤ lo) :
    ceilPow2 (hi - splitPoint n - (lo - splitPoint n)) ∣ lo - splitPoint n := by
  have same : hi - splitPoint n - (lo - splitPoint n) = hi - lo := by omega
  rw [same]
  obtain ⟨e, eq, size⟩ := ceilPow2_spec (hi - lo)
  rw [eq] at aligned ⊢
  have kpow := splitPoint_pow n
  have := splitPoint_spec two
  have := splitPoint_pos n
  have small : 2 ^ e ≤ splitPoint n := by
    rcases Nat.lt_or_ge (splitPoint n) (2 ^ e) with big | small
    · have := pow_ge_double_of_lt (kpow ▸ big)
      rw [← kpow] at this
      have := Nat.eq_zero_of_dvd_of_lt aligned (by omega)
      omega
    · exact small
  exact Nat.dvd_sub aligned (kpow ▸ pow_dvd_pow_of_le (kpow ▸ small))

end Silmaril.Proofs.Formats.Mtc
