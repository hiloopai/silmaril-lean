module

public import Silmaril.Prelude.Pages.Defs
import Init.Data.List.Nat.TakeDrop
import Init.Omega

@[expose] public section

namespace Silmaril.Proofs.Prelude.Pages

open Silmaril Silmaril.KBytes Silmaril.PageLike

/-! ## `KBytesPage`: connection between `PageLike.toList` and `KBytes.toList`

`PageLike.toList p = List.ofFn (PageLike.get p)` for any `PageLike` instance.
For `KBytesPage n`, the instance sets
`PageLike.get p i = UInt8.ofNat (p.bytes.byte i.val)`.

The theorems below connect this to `KBytes.toList p.bytes` via
`KBytes.get?_eq`, which the framing proofs rely on.
-/

/-- For a `KBytesPage`, `PageLike.toList` agrees with `KBytes.toList`. -/
theorem KBytesPage.toList_eq {n : Nat} (p : KBytesPage n) :
    PageLike.toList p = p.bytes.toList := by
  apply List.ext_getElem
      (by rw [PageLike.length_toList, KBytes.length_toList p.bytes p.bytes_wf, p.bytes_len])
  intro i hi _
  have hi_n : i < n := by rwa [PageLike.length_toList] at hi
  rw [PageLike.getElem_toList p ⟨i, hi_n⟩]
  -- Goal: PageLike.get p ⟨i, hi_n⟩ = p.bytes.toList[i]'_
  -- Definitionally: get p ⟨i, hi_n⟩ = UInt8.ofNat (p.bytes.byte i)
  show UInt8.ofNat (p.bytes.byte i) = p.bytes.toList[i]'_
  have hi_len : i < p.bytes.len := by rw [p.bytes_len]; exact hi_n
  have hi_tl  : i < p.bytes.toList.length := by rwa [KBytes.length_toList p.bytes p.bytes_wf]
  have hget := KBytes.get?_eq p.bytes p.bytes_wf i
  simp only [KBytes.get?, ite_eq_left hi_len, List.getElem?_eq_getElem hi_tl] at hget
  exact Option.some.inj hget

/-- `PageLike.toList` of the all-zeros page is `n` zeros. -/
theorem KBytesPage.toList_zeros (n : Nat) :
    PageLike.toList (KBytesPage.zeros n) = List.replicate n (0 : UInt8) := by
  rw [KBytesPage.toList_eq]
  exact KBytes.toList_zeros n

/-! ## `SetToList (KBytesPage n) n`

Derives from the `GetSetSame` and `GetSetOther` instances proved in
`Silmaril.Prelude.Page.KBytesAdapter` (#6714), following the same
proof pattern as the private `setToList_aux` there.
-/

instance instSetToListKBytesPage {n : Nat} : PageLike.SetToList (KBytesPage n) n where
  set_toList p i b := by
    simp only [PageLike.toList]
    apply List.ext_getElem (by simp [List.length_ofFn, List.length_set])
    intro k hk _
    rw [List.getElem_ofFn]
    have hk' : k < n := by simpa [List.length_ofFn, List.length_set] using hk
    by_cases h : k = i.val
    · subst h
      rw [List.getElem_set_self]
      exact PageLike.get_set_same p i b
    · rw [List.getElem_set_ne (fun heq => h heq.symm), List.getElem_ofFn]
      exact PageLike.get_set_other p i ⟨k, hk'⟩ b (fun heq => h (congrArg Fin.val heq).symm)

/-! ## `frameFullAux` properties -/

/-- `frameFullAux b hb n hn k off` has exactly `k` pages when `off + k * n ≤ b.len`. -/
theorem frameFullAux_length (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    ∀ (k off : Nat), off + k * n ≤ b.len →
    (KBytes.frameFullAux b hb n hn k off).length = k := by
  intro k; induction k with
  | zero => simp [KBytes.frameFullAux]
  | succ k ih =>
    intro off h
    have hkn : (k + 1) * n = k * n + n := Nat.succ_mul k n
    simp only [KBytes.frameFullAux, dite_eq_left (show off + n ≤ b.len by omega),
      List.length_cons, ih (off + n) (by omega)]

/-- Joining `PageLike.toList` of all full pages gives `(b.toList.drop off).take (k * n)`. -/
theorem frameFullAux_join (b : KBytes) (hb : b.wf = true) (n : Nat) (hn : 0 < n) :
    ∀ (k off : Nat), off + k * n ≤ b.len →
    ((KBytes.frameFullAux b hb n hn k off).map PageLike.toList).flatten =
      (b.toList.drop off).take (k * n) := by
  intro k; induction k with
  | zero => simp [KBytes.frameFullAux]
  | succ k ih =>
    intro off h
    have hkn : (k + 1) * n = k * n + n := Nat.succ_mul k n
    simp only [KBytes.frameFullAux, dite_eq_left (show off + n ≤ b.len by omega),
      List.map_cons, List.flatten_cons]
    rw [KBytesPage.toList_eq,
        KBytes.toList_slice b off n hb (by omega),
        ih (off + n) (by omega)]
    have hdrop : b.toList.drop (off + n) = (b.toList.drop off).drop n := by
      rw [← List.drop_drop]
    rw [hdrop, ← List.take_add, show n + k * n = (k + 1) * n from by omega]

/-- Index law: page `i` (0-indexed) in `frameFullAux` holds bytes
`off + i*n` through `off + (i+1)*n - 1`. -/
theorem frameFullAux_get {n : Nat} (b : KBytes) (hb : b.wf = true) (hn : 0 < n) :
    ∀ (k off i : Nat) (_hi : i < k)
        (_hki : off + k * n ≤ b.len)
        (h : i < (KBytes.frameFullAux b hb n hn k off).length),
    PageLike.toList ((KBytes.frameFullAux b hb n hn k off)[i]'h) =
      (b.toList.drop (off + i * n)).take n := by
  intro k; induction k with
  | zero => intro off i _hi; exact absurd _hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro off i _hi _hki h
    have hkn : (k + 1) * n = k * n + n := Nat.succ_mul k n
    simp only [KBytes.frameFullAux, dite_eq_left (show off + n ≤ b.len by omega)]
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero]
      rw [KBytesPage.toList_eq, KBytes.toList_slice b off n hb (by omega)]
      simp
    | succ i =>
      simp only [List.getElem_cons_succ]
      -- Rewrite the goal's RHS offset to match what ih produces, then close by ih.
      have hkni : Nat.succ i * n = i * n + n := Nat.succ_mul i n
      rw [show off + Nat.succ i * n = (off + n) + i * n from by omega]
      exact ih (off + n) i (by omega) (by omega) (by
        rw [frameFullAux_length b hb n hn k (off + n) (by omega)]
        exact Nat.lt_of_succ_lt_succ _hi)

end Silmaril.Proofs.Prelude.Pages
