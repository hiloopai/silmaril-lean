module

public import Silmaril.Formats.Base58.Defs
import Mathlib.Data.Nat.Digits.Lemmas

public section

namespace Silmaril.Proofs.Formats.Base58

open Silmaril.Base58.Internal

private theorem value_eq_ofDigits (base : Nat) (ds : List Nat) :
    ds.foldl (fun acc d => base * acc + d) 0 = Nat.ofDigits base ds.reverse := by
  rw [Nat.ofDigits_eq_foldr, List.foldr_reverse]
  congr 1
  funext acc d
  exact Nat.add_comm _ _

private theorem head_ne_zero_digits (base n : Nat) :
    (Nat.digits base n).reverse.head? ≠ some 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · have h : Nat.digits base n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    simpa [List.head?_reverse, List.getLast?_eq_some_getLast, h] using
      Nat.getLast_digit_ne_zero base hn

private theorem dropWhile_ne_zero (ds : List Nat) :
    (ds.dropWhile (· == 0)).head? ≠ some 0 := by
  intro h
  simpa [h] using List.head?_dropWhile_not (· == (0 : Nat)) ds

private theorem takeWhile_eq_zeros (ds : List Nat) :
    ds.takeWhile (· == 0) = List.replicate (ds.takeWhile (· == 0)).length 0 := by
  refine List.eq_replicate_iff.mpr ⟨rfl, fun d hd => ?_⟩
  have h := List.all_eq_true.mp (List.all_takeWhile (p := (· == 0)) (l := ds)) d hd
  simpa using h

private theorem split_zeros {ds : List Nat} (h : ds.head? ≠ some 0) (n : Nat) :
    ((List.replicate n 0 ++ ds).takeWhile (· == 0)).length = n ∧
      (List.replicate n 0 ++ ds).dropWhile (· == 0) = ds := by
  have hzeros : ∀ a ∈ List.replicate n (0 : Nat), (a == 0) = true := by
    intro a ha
    simp [List.eq_of_mem_replicate ha]
  rw [List.takeWhile_append_of_pos hzeros, List.dropWhile_append_of_pos hzeros]
  cases ds with
  | nil => simp
  | cons d ds =>
    have hd : d ≠ 0 := by simpa using h
    simp [hd]

private theorem rebase_lt {source target : Nat} (ht : 1 < target) (ds : List Nat) :
    ∀ d ∈ rebase source target ds, d < target := by
  intro d hd
  simp only [rebase, List.mem_append, List.mem_reverse] at hd
  rcases hd with hz | hd
  · simpa [List.eq_of_mem_replicate hz] using Nat.lt_trans Nat.zero_lt_one ht
  · exact Nat.digits_lt_base ht hd

private theorem rebase_inverse {source target : Nat} (hs : 1 < source) (ds : List Nat)
    (hds : ∀ d ∈ ds, d < source) : rebase target source (rebase source target ds) = ds := by
  let significant := ds.dropWhile (· == 0)
  let zeros := (ds.takeWhile (· == 0)).length
  let value := significant.foldl (fun acc d => source * acc + d) 0
  change rebase target source (List.replicate zeros 0 ++ (Nat.digits target value).reverse) = ds
  obtain ⟨hz, hd⟩ := split_zeros (head_ne_zero_digits target value) zeros
  unfold rebase
  dsimp only
  rw [hz, hd, value_eq_ofDigits, List.reverse_reverse, Nat.ofDigits_digits]
  have hbound : ∀ d ∈ significant.reverse, d < source :=
    fun d hd => hds d (List.dropWhile_subset _ (List.mem_reverse.mp hd))
  have hlast (hne : significant.reverse ≠ []) : significant.reverse.getLast hne ≠ 0 := by
    rw [List.getLast_reverse]
    have hhead : significant.head? ≠ some 0 := dropWhile_ne_zero ds
    rw [List.head?_eq_some_head (fun h => hne (by simp [h]))] at hhead
    exact fun h => hhead (congrArg some h)
  rw [show value = Nat.ofDigits source significant.reverse from value_eq_ofDigits _ _,
    Nat.digits_ofDigits source hs _ hbound hlast, List.reverse_reverse]
  rw [← takeWhile_eq_zeros ds, List.takeWhile_append_dropWhile]

private theorem digitValue?_digitChar (i : Fin 58) :
    digitValue? (digitChar i.val) = some i.val :=
  (by decide +kernel : ∀ j : Fin 58, digitValue? (digitChar j.val) = some j.val) i

private theorem digitValue?_eq_some_iff {c : Char} {d : Nat} :
    digitValue? c = some d ↔ d < 58 ∧ digitChar d = c := by
  constructor
  · intro h
    obtain ⟨hd, hc, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp h
    have bound : d < 58 := hd
    exact ⟨bound, by simpa [digitChar, Nat.mod_eq_of_lt bound] using hc⟩
  · rintro ⟨hd, rfl⟩
    exact digitValue?_digitChar ⟨d, hd⟩

private theorem digitValues_eq_some_iff {cs : List Char} {ds : List Nat} :
    cs.mapM digitValue? = some ds ↔ (∀ d ∈ ds, d < 58) ∧ ds.map digitChar = cs := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp
  | cons c cs ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, digitValue?_eq_some_iff, ih]
    constructor
    · rintro ⟨d, ⟨hd, rfl⟩, rest, ⟨hrest, rfl⟩, rfl⟩
      exact ⟨List.forall_mem_cons.mpr ⟨hd, hrest⟩, rfl⟩
    · cases ds with
      | nil => simp
      | cons d rest =>
        simp only [List.map_cons, List.cons.injEq, List.forall_mem_cons]
        rintro ⟨⟨hd, hrest⟩, hc, hcs⟩
        exact ⟨d, ⟨hd, hc⟩, rest, ⟨hrest, hcs⟩, rfl, rfl⟩

private theorem map_byte_digits {ds : List Nat} (hds : ∀ d ∈ ds, d < 256) :
    (ds.map UInt8.ofNat).map UInt8.toNat = ds := by
  rw [List.map_map]
  calc
    ds.map (UInt8.toNat ∘ UInt8.ofNat) = ds.map id :=
      List.map_congr_left fun d hd => by simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (hds d hd)]
    _ = ds := List.map_id _

private theorem rebase_zero_cons (source target : Nat) (ds : List Nat) :
    rebase source target (0 :: ds) = 0 :: rebase source target ds := by
  simp [rebase, List.replicate_succ]

theorem encode_zero_cons (bytes : List UInt8) :
    Silmaril.Base58.encode (0 :: bytes) = "1" ++ Silmaril.Base58.encode bytes := by
  simp only [Silmaril.Base58.encode, List.map_cons, show (0 : UInt8).toNat = 0 by decide,
    rebase_zero_cons, show digitChar 0 = '1' by decide]
  exact String.ofList_append (l₁ := ['1'])

theorem decode?_one_append (text : String) :
    Silmaril.Base58.decode? ("1" ++ text) = (Silmaril.Base58.decode? text).map (0 :: ·) := by
  have htext : ("1" ++ text).toList = '1' :: text.toList := String.toList_append
  simp only [Silmaril.Base58.decode?, htext, List.mapM_cons, Option.bind_eq_bind,
    show digitValue? '1' = some 0 by decide +kernel, Option.bind_some, Option.pure_def]
  cases text.toList.mapM digitValue? with
  | none => rfl
  | some ds => simp [rebase_zero_cons]

theorem decode?_encode (bytes : List UInt8) :
    Silmaril.Base58.decode? (Silmaril.Base58.encode bytes) = some bytes := by
  unfold Silmaril.Base58.decode? Silmaril.Base58.encode
  rw [String.toList_ofList, digitValues_eq_some_iff.mpr ⟨rebase_lt (by decide) _, rfl⟩]
  have hbytes : ∀ d ∈ bytes.map UInt8.toNat, d < 256 := by
    simpa using fun (b : UInt8) (_ : b ∈ bytes) => b.toNat_lt
  simp [rebase_inverse (by decide : 1 < 256) _ hbytes, List.map_map, Function.comp_def]

theorem encode_of_decode? {text : String} {bytes : List UInt8}
    (h : Silmaril.Base58.decode? text = some bytes) :
    Silmaril.Base58.encode bytes = text := by
  simp only [Silmaril.Base58.decode?, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨ds, hds, rfl⟩ := h
  obtain ⟨hb, htext⟩ := digitValues_eq_some_iff.mp hds
  rw [Silmaril.Base58.encode, map_byte_digits (rebase_lt (by decide) ds),
    rebase_inverse (by decide) ds hb, htext, String.ofList_toList]

end Silmaril.Proofs.Formats.Base58
