module

public import Silmaril.Prelude.Pages.Defs
import Silmaril.Proofs.Prelude.Pages.Basic
import Init.Data.Nat.Div

/-! # Page-structured collections and KBytes framing: main theorems

Theorems are stated in terms of `PageLike.toList p` (the byte list defined
as `List.ofFn (PageLike.get p)`).  Proof implementations live in
`Silmaril.Proofs.Prelude.Pages.Basic`.

## `KBytesPage` laws

`GetSetSame`, `GetSetOther` are proved in `Silmaril.Prelude.Page.KBytesAdapter`
(PR #6714).  `SetToList` is proved in `Basic` and re-exported here.
-/

@[expose] public section

namespace Silmaril

open Silmaril.Proofs.Prelude.Pages

/-! ## KBytesPage: byte-list properties -/

/-- `PageLike.toList` agrees with the underlying `KBytes.toList`. -/
theorem KBytesPage.toList_eq_bytesToList {n : Nat} (p : KBytesPage n) :
    PageLike.toList p = p.bytes.toList :=
  KBytesPage.toList_eq p

/-- `PageLike.toList (KBytesPage.zeros n) = List.replicate n 0`. -/
theorem KBytesPage.toList_zeros (n : Nat) :
    PageLike.toList (KBytesPage.zeros n) = List.replicate n (0 : UInt8) :=
  Proofs.Prelude.Pages.KBytesPage.toList_zeros n

/-- `toList (set p i b) = (toList p).set i.val b`. -/
instance {n : Nat} : PageLike.SetToList (KBytesPage n) n :=
  Proofs.Prelude.Pages.instSetToListKBytesPage

/-! ## PageColl: collection theorems -/

/-- A `PageColl` from a list recovers the list. -/
theorem PageColl.toList_ofList {n : Nat} (pages : List (KBytesPage n)) :
    (KTokens.ofList pages).toList = pages :=
  KTokens.toList_ofList pages

/-- Size of a `KTokens`-backed page collection equals the number of pages. -/
theorem PageColl.size_ofList {n : Nat} (pages : List (KBytesPage n)) :
    (KTokens.ofList pages).size = pages.length := by
  rw [KTokens.size_eq, KTokens.toList_ofList]

/-! ## FramedKBytes: frame theorems -/

/-- The logical length of a framed bytes is the original byte count. -/
@[simp]
theorem FramedKBytes.logicalLen_frame (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    (KBytes.frame b hb n hn).logicalLen = b.len := by
  simp only [KBytes.frame]
  by_cases htail : b.len % n = 0 <;> simp [htail]

/-- Capacity bound: the logical length ≤ pages' capacity. -/
theorem FramedKBytes.capacity_bound (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    b.len ≤ (KBytes.frame b hb n hn).pages.size * n :=
  logicalLen_frame b hb n hn ▸ (KBytes.frame b hb n hn).logicalLen_le

/-- The number of pages equals `⌈b.len / n⌉ = (b.len + n - 1) / n`. -/
theorem FramedKBytes.size_frame (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    (KBytes.frame b hb n hn).pages.size = (b.len + n - 1) / n := by
  -- Unfold frame first; then case-split so ↓reduceDIte exposes the struct
  -- before KTokens.size_eq/toList_ofList are applied.
  simp only [KBytes.frame]
  by_cases htail : b.len % n = 0
  · simp only [htail, ↓reduceDIte, KTokens.size_eq, KTokens.toList_ofList]
    rw [frameFullAux_length b hb n hn (b.len / n) 0 (by simp; exact Nat.div_mul_le_self _ _)]
    -- Goal: b.len / n = (b.len + n - 1) / n
    have hmod  := Nat.div_add_mod b.len n
    have hcomm : b.len / n * n = n * (b.len / n) := Nat.mul_comm _ _
    have hbl   : b.len / n * n = b.len := by omega
    symm
    exact Nat.div_eq_of_lt_le
      (by have h1 : (b.len / n) * n = b.len := hbl; omega)
      (by have h1 : (b.len / n + 1) * n = b.len / n * n + n := Nat.succ_mul _ _; omega)
  · simp only [htail, ↓reduceDIte, KTokens.size_eq, KTokens.toList_ofList,
               List.length_append, List.length_singleton]
    rw [frameFullAux_length b hb n hn (b.len / n) 0 (by simp; exact Nat.div_mul_le_self _ _)]
    -- Goal: b.len / n + 1 = (b.len + n - 1) / n
    have hlt   : b.len % n < n := Nat.mod_lt b.len hn
    have hmod  := Nat.div_add_mod b.len n
    have hcomm : b.len / n * n = n * (b.len / n) := Nat.mul_comm _ _
    have hbmod : b.len / n * n + b.len % n = b.len := by omega
    have hpos  : 0 < b.len % n := Nat.pos_of_ne_zero htail
    symm
    exact Nat.div_eq_of_lt_le
      (by have h1 : (b.len / n + 1) * n = b.len / n * n + n := Nat.succ_mul _ _; omega)
      (by have h1 : (b.len / n + 1 + 1) * n = b.len / n * n + n + n := by
            have ha := Nat.add_mul (b.len / n + 1) 1 n
            have hb := Nat.add_mul (b.len / n) 1 n
            omega
          omega)

/-- For exact alignment (`n ∣ b.len`), the capacity equals the logical length. -/
theorem FramedKBytes.exact_aligned (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n)
    (hdvd : n ∣ b.len) :
    (KBytes.frame b hb n hn).pages.size * n = b.len := by
  rw [size_frame]
  obtain ⟨k, hk⟩ := hdvd
  rw [hk]
  cases k with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add]
    have h : (n - 1) / n = 0 := Nat.div_eq_of_lt (by omega)
    simp [h]
  | succ k =>
    have h_div : (n * (k + 1) + n - 1) / n = k + 1 := by
      apply Nat.div_eq_of_lt_le
      · have h1 : (k + 1) * n = k * n + n := by have ha := Nat.add_mul k 1 n; omega
        have h2 : n * (k + 1) = (k + 1) * n := Nat.mul_comm n (k + 1)
        omega
      · have h1 : (k + 1 + 1) * n = k * n + n + n := by
          have ha := Nat.add_mul (k + 1) 1 n
          have hb := Nat.add_mul k 1 n
          omega
        have h2 : n * (k + 1) = (k + 1) * n := Nat.mul_comm n (k + 1)
        have h3 : (k + 1) * n = k * n + n := by have ha := Nat.add_mul k 1 n; omega
        omega
    rw [h_div]
    exact Nat.mul_comm (k + 1) n

/-- Index law for full pages: page `i` (0-indexed) holds bytes
`i*n` through `(i+1)*n - 1`. -/
theorem FramedKBytes.full_page_index (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n)
    (i : Nat) (hi : i < b.len / n) :
    ∃ h : i < (KBytes.frame b hb n hn).pages.size,
    PageLike.toList ((KBytes.frame b hb n hn).pages.toList[i]'(by
        rw [KTokens.size_eq] at h; exact h)) =
      (b.toList.drop (i * n)).take n := by
  simp only [KBytes.frame]
  by_cases htail : b.len % n = 0
  · simp only [htail, ↓reduceDIte, KTokens.toList_ofList, KTokens.size_eq]
    have hlen : (KBytes.frameFullAux b hb n hn (b.len / n) 0).length = b.len / n :=
      frameFullAux_length b hb n hn (b.len / n) 0 (by simp; exact Nat.div_mul_le_self _ _)
    exact ⟨by omega, by
      rw [frameFullAux_get b hb hn (b.len / n) 0 i hi (by simp; exact Nat.div_mul_le_self _ _)
            (by omega)]
      simp⟩
  · simp only [htail, ↓reduceDIte, KTokens.toList_ofList, KTokens.size_eq]
    have hlen : (KBytes.frameFullAux b hb n hn (b.len / n) 0).length = b.len / n :=
      frameFullAux_length b hb n hn (b.len / n) 0 (by simp; exact Nat.div_mul_le_self _ _)
    exact ⟨by simp [hlen]; omega, by
      rw [List.getElem_append_left (by simp [hlen]; omega)]
      rw [frameFullAux_get b hb hn (b.len / n) 0 i hi (by simp; exact Nat.div_mul_le_self _ _)
            (by simp [hlen]; exact hi)]
      simp⟩

/-- Round-trip: joining all pages and taking the first `b.len` bytes recovers `b.toList`. -/
theorem FramedKBytes.round_trip (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    ((KBytes.frame b hb n hn).pages.toList.map PageLike.toList).flatten.take
        (KBytes.frame b hb n hn).logicalLen =
      b.toList := by
  simp only [KBytes.frame]
  by_cases htail : b.len % n = 0
  · -- Exact alignment: fullList covers all of b
    simp only [htail, ↓reduceDIte, KTokens.toList_ofList]
    rw [frameFullAux_join b hb n hn (b.len / n) 0 (by simp; exact Nat.div_mul_le_self _ _)]
    simp only [List.drop_zero]
    have hmod  := Nat.div_add_mod b.len n
    have hcomm : b.len / n * n = n * (b.len / n) := Nat.mul_comm _ _
    have hbl   : b.len / n * n = b.len := by omega
    have hlen  : b.toList.length = b.len := KBytes.length_toList b hb
    rw [hbl, List.take_of_length_le (by rw [List.length_take, hlen]; omega),
        List.take_of_length_le (by rw [hlen]; exact Nat.le_refl _)]
  · -- Partial last page
    simp only [htail, ↓reduceDIte, KTokens.toList_ofList]
    rw [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton]
    rw [frameFullAux_join b hb n hn (b.len / n) 0 (by simp; exact Nat.div_mul_le_self _ _)]
    simp only [List.drop_zero]
    -- Last page: (b.slice (numFull*n) tailLen ++ zeros (n - tailLen)).toList
    have hmod  := Nat.div_add_mod b.len n
    have htlt  : b.len % n < n := Nat.mod_lt b.len hn
    have hcomm : b.len / n * n = n * (b.len / n) := Nat.mul_comm _ _
    have h_eq  : b.len / n * n + b.len % n = b.len := by omega
    have hlen  : b.toList.length = b.len := KBytes.length_toList b hb
    -- last page toList = (b.toList.drop (b.len/n*n)).take (b.len%n) ++ replicate (n-b.len%n) 0
    rw [KBytesPage.toList_eq, KBytes.toList_append,
        KBytes.toList_slice b (b.len / n * n) (b.len % n) hb (by omega),
        KBytes.toList_zeros]
    rw [← List.append_assoc, ← List.take_add]
    rw [h_eq, show b.toList.take b.len = b.toList from
          List.take_of_length_le (by rw [hlen]; exact Nat.le_refl _)]
    rw [← hlen, List.take_left]

/-- Padding zero: bytes beyond `logicalLen % n` on the last page are 0x00. -/
theorem FramedKBytes.padding_zero (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n)
    (htail : b.len % n ≠ 0) :
    let f := KBytes.frame b hb n hn
    let lastIdx := f.pages.size - 1
    ∃ (h : lastIdx < f.pages.size),
    let lastPage := (f.pages.toList[lastIdx]'(by rw [KTokens.size_eq] at h; exact h))
    (PageLike.toList lastPage).drop (b.len % n) =
        List.replicate (n - b.len % n) (0 : UInt8) := by
  simp only [KBytes.frame, KTokens.toList_ofList, KTokens.size_eq, htail, ↓reduceDIte]
  have hlen : (KBytes.frameFullAux b hb n hn (b.len / n) 0).length = b.len / n :=
    frameFullAux_length b hb n hn (b.len / n) 0 (by simp; exact Nat.div_mul_le_self _ _)
  have htlt  : b.len % n < n := Nat.mod_lt b.len hn
  -- Provide existence: lastIdx < pages.size
  refine ⟨by simp [hlen], ?_⟩
  -- Simplify index: (fullList ++ [page]).length - 1 = fullList.length
  simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  -- Rewrite fullList.length = b.len/n, then access the last (singleton) element
  rw [List.getElem_append_right (Nat.le_refl _)]
  simp only [Nat.sub_self, List.getElem_cons_zero]
  -- lastPage.bytes = b.slice (b.len/n*n) (b.len%n) ++ zeros (n - b.len%n)
  rw [KBytesPage.toList_eq, KBytes.toList_append,
      KBytes.toList_slice b (b.len / n * n) (b.len % n) hb (by
        have hmod  := Nat.div_add_mod b.len n
        have hcomm : b.len / n * n = n * (b.len / n) := Nat.mul_comm _ _
        omega),
      KBytes.toList_zeros]
  -- drop (b.len%n) of ((b.toList.drop (b.len/n*n)).take (b.len%n) ++ replicate (n-b.len%n) 0)
  have hlen_tail : ((b.toList.drop (b.len / n * n)).take (b.len % n)).length = b.len % n := by
    rw [List.length_take, List.length_drop]
    have hbl   := KBytes.length_toList b hb
    have hmod  := Nat.div_add_mod b.len n
    have hcomm : b.len / n * n = n * (b.len / n) := Nat.mul_comm _ _
    rw [hbl]; omega
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
  simp

end Silmaril
