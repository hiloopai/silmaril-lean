module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Optional.Defs
public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Thms
public import Silmaril.Formats.Parquet.Hybrid.Thms
public import Silmaril.Formats.Parquet.Plain.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatColumn.Expanded

theorem fill_iff : ∀ (levels : List Nat) (values : List Int32) (slots : List (Option Int32)),
    fill levels values = some slots ↔ Assemble levels values slots
  | [], [], slots => by
    simp only [fill, Option.some.injEq]
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | [], _ :: _, slots => by simp only [fill, reduceCtorEq, false_iff]; intro h; cases h
  | 0 :: levels, values, slots => by
    simp only [fill]
    constructor
    · intro h
      obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .absent ((fill_iff levels values rest).mp hr)
    · intro h
      cases h with
      | absent rest => simp [(fill_iff levels values _).mpr rest]
  | 1 :: levels, [], slots => by simp only [fill, reduceCtorEq, false_iff]; intro h; cases h
  | 1 :: levels, value :: values, slots => by
    simp only [fill]
    constructor
    · intro h
      obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .present value ((fill_iff levels values rest).mp hr)
    · intro h
      cases h with
      | present _ rest => simp [(fill_iff levels values _).mpr rest]
  | (n + 2) :: levels, values, slots => by
    simp only [fill, reduceCtorEq, false_iff]; intro h; cases h

theorem assemble_counts {levels : List Nat} {values : List Int32} {slots : List (Option Int32)}
    (h : Assemble levels values slots) :
    values.length = levels.count 1 ∧ slots.length = levels.length ∧ slots.count none = levels.count 0 := by
  induction h with
  | nil => simp
  | present v _ ih => simp_all
  | absent _ ih => simp_all

theorem wire_length {n : Nat} {bytes : List UInt8} {levels : List Nat} (hn : n < Hybrid.runLimit)
    (h : Hybrid.Wire 1 n bytes levels) : levels.length = n := by
  have ok : Hybrid.decode 1 n ⟨n, bytes.length⟩ (Silmaril.Formats.Bytes.ofList bytes) = .ok levels :=
    Hybrid.decode_ok_iff.mpr ⟨by decide, hn, Nat.le_refl _, by simp, by simpa using h⟩
  exact Hybrid.decode_length ok

theorem plain_length {count : Nat} {bytes : List UInt8} {ints : List Int32}
    (h : Plain.decodeInt32 count (Silmaril.Formats.Bytes.ofList bytes) = .ok ints) : ints.length = count := by
  unfold Plain.decodeInt32 at h
  obtain ⟨_, words, _, hlen, _, hmap⟩ := Plain.decodeFixedWidth_ok_iff.mp h
  rw [hmap, List.length_map, hlen]

theorem check_iff (counts : V2Counts) (levels values : List UInt8) (slots : List (Option Int32)) :
    checkOptionalV2Int32 counts levels values = some slots ↔ OptionalV2Int32 counts levels values slots := by
  unfold checkOptionalV2Int32 OptionalV2Int32
  constructor
  · intro h
    split at h
    · rename_i guards
      obtain ⟨g1, g2, g3⟩ := guards
      split at h
      · cases h
      · rename_i definitions hdec
        obtain ⟨_, hrun, _, _, wire⟩ := Hybrid.decode_ok_iff.mp hdec
        simp only [Silmaril.Formats.Bytes.toList_ofList] at wire
        split at h
        · rename_i hd
          obtain ⟨hle, hnulls⟩ := hd
          split at h
          · rename_i ints hints
            have hl := plain_length hints
            refine ⟨⟨g1, g2, hrun⟩, g3, definitions, ints, wire, hle, hnulls, ?_,
              (fill_iff definitions ints slots).mp h⟩
            rw [plainInt32_iff_decode, hl]
            exact hints
          · cases h
        · cases h
    · cases h
  · rintro ⟨⟨g1, g2, hrun⟩, g3, definitions, ints, wire, hle, hnulls, hplain, hasm⟩
    have hdec : Hybrid.decode 1 counts.numValues ⟨counts.numValues, levels.length⟩
        (Silmaril.Formats.Bytes.ofList levels) = .ok definitions :=
      Hybrid.decode_ok_iff.mpr ⟨by decide, hrun, Nat.le_refl _, by simp, by simpa using wire⟩
    have hcount := (assemble_counts hasm).1
    rw [plainInt32_iff_decode, hcount] at hplain
    split
    · rw [hdec]
      dsimp only
      split
      · rw [hplain]
        exact (fill_iff definitions ints slots).mpr hasm
      · rename_i hn
        exact absurd ⟨hle, hnulls⟩ hn
    · rename_i hn
      exact absurd ⟨g1, g2, g3⟩ hn

theorem count_zero_one : ∀ {levels : List Nat}, (∀ d ∈ levels, d ≤ 1) →
    levels.count 0 + levels.count 1 = levels.length
  | [], _ => rfl
  | d :: ds, h => by
    have ih := count_zero_one (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hd := h d (List.mem_cons_self ..)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl <;> simp <;> omega

theorem counts {counts : V2Counts} {levels values : List UInt8} {slots : List (Option Int32)}
    (h : OptionalV2Int32 counts levels values slots) :
    slots.length = counts.numValues ∧ slots.count none = counts.nulls ∧
      values.length = 4 * (counts.numValues - counts.nulls) := by
  obtain ⟨⟨_, _, hrun⟩, _, definitions, ints, wire, hle, hnulls, hplain, hasm⟩ := h
  have hwl := wire_length hrun wire
  obtain ⟨hil, hsl, hsn⟩ := assemble_counts hasm
  have h01 := count_zero_one hle
  refine ⟨by rw [hsl, hwl], by rw [hsn, hnulls], ?_⟩
  rw [plainInt32_length hplain, hil]
  omega

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded.Optional
