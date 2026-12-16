module

public import Silmaril.Dwarf.Names.Folding.Defs

/-! # Search in disjoint Unicode intervals and the bounded hash accumulator -/

public section
namespace Silmaril.Proofs.Dwarf.Names.Folding
open Silmaril.Dwarf.Names.Folding

private def okFrom (lo : Nat) : List Range → Bool
  | [] => true
  | r :: rs =>
    decide (lo ≤ r.first ∧ r.first ≤ r.last ∧ 0 < r.target ∧
      (r.image r.last < 0xd800 ∨ (0xe000 ≤ r.target ∧ r.image r.last < 0x110000))) &&
    okFrom (r.last + 1) rs

set_option maxRecDepth 8192 in
private theorem ordered : okFrom 0 ranges = true := by decide +kernel

private theorem bounds {lo : Nat} {rs : List Range} (ok : okFrom lo rs)
    {r : Range} (hr : r ∈ rs) :
    lo ≤ r.first ∧ ∀ i, r.Covers i → Nat.isValidChar (r.image i) := by
  induction rs generalizing lo with
  | nil => simp at hr
  | cons a rs ih =>
    simp only [okFrom, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨ok.1.1, ?_⟩
      intro i hi
      unfold Range.Covers at hi
      simp only [Range.image, Nat.isValidChar] at *
      omega
    · obtain ⟨hb, hv⟩ := ih ok.2 hr
      exact ⟨by omega, hv⟩

private theorem search_iff {rs : List Range} {lo : Nat} (ok : okFrom lo rs) (i j : Nat) :
    search i rs = j ↔ Maps rs i j := by
  induction rs generalizing lo with
  | nil => simp [search, Maps, eq_comm]
  | cons r rs ih =>
    simp only [okFrom, Bool.and_eq_true, decide_eq_true_eq] at ok
    have tail (hle : i ≤ r.last) (s : Range) (hs : s ∈ rs) : ¬s.Covers i := by
      have hb := (bounds ok.2 hs).1
      unfold Range.Covers
      omega
    rw [search]
    by_cases h : i < r.first
    · have no : ∀ s ∈ r :: rs, ¬s.Covers i := by
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · unfold Range.Covers; omega
        · exact tail (by omega) s hs
      rw [ite_eq_left h]
      unfold Maps
      grind
    · rw [ite_eq_right h]
      by_cases hit : r.Covers i
      · rw [ite_eq_left hit]
        have no := tail hit.2.1
        unfold Maps
        grind
      · rw [ite_eq_right hit, ih ok.2]
        simp [Maps, hit]

theorem simple_iff (ch : Char) (j : Nat) :
    (simple ch).toNat = j ↔ Maps ranges ch.toNat j := by
  have hv : Nat.isValidChar (search ch.toNat ranges) := by
    rcases (search_iff ordered ch.toNat _).mp rfl with ⟨r, hr, hc, eq⟩ | ⟨eq, _⟩
    · rw [eq]; exact (bounds ordered hr).2 _ hc
    · rw [eq]; exact ch.valid
  unfold simple
  rw [Char.ofNat, dite_eq_left hv]
  simp only [Char.toNat, Char.ofNatAux]
  exact search_iff ordered ch.toNat j

private theorem reduced (bs : List UInt8) (acc : Nat) :
    bs.foldl step (acc % 2^32) = polynomial acc bs % 2^32 := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    have he : step (acc % 2^32) b = (33 * acc + b.toNat) % 2^32 := by
      unfold step
      omega
    rw [List.foldl_cons, he, polynomial, ih]

theorem hash {bs : List UInt8} {h : Nat} (ok : hash? bs = some h) : HasHash bs h := by
  unfold hash? at ok
  split at ok
  next => cases ok
  next s _ =>
    split at ok
    next valid =>
      cases Option.some.inj ok
      exact ⟨valid.1, s, valid.2, reduced _ 5381⟩
    next => cases ok

theorem complete {bs : List UInt8} {h : Nat} (spec : HasHash bs h) : hash? bs = some h := by
  obtain ⟨hz, s, eq, rfl⟩ := spec
  have hs : String.fromUTF8? ⟨bs.toArray⟩ = some s := by
    rw [← eq]
    simp [String.fromUTF8?]
    exact s.isValidUTF8
  unfold hash?
  rw [hs]
  dsimp only
  rw [ite_eq_left ⟨hz, eq⟩]
  exact congrArg some (reduced _ 5381)

end Silmaril.Proofs.Dwarf.Names.Folding
