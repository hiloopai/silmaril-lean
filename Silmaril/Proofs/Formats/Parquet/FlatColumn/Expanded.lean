module

public import Silmaril.Formats.Parquet.FlatColumn.Expanded.Defs
public import Silmaril.Formats.Parquet.Plain.Thms

public section

namespace Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded

open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.FlatColumn.Expanded

theorem forall₂_iff_map :
    ∀ {words : List (List UInt8)} {ints : List Int32},
      List.Forall₂ Int32Word words ints ↔
        (∀ w ∈ words, w.length = 4) ∧ ints = words.map (fun w => (Plain.readUInt32Word w).toInt32)
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | w :: ws, i :: is => by
    rw [List.forall₂_cons, forall₂_iff_map]
    simp only [Int32Word, List.mem_cons, forall_eq_or_imp, List.map_cons, List.cons.injEq]
    constructor
    · rintro ⟨⟨hl, hi⟩, ⟨hall, his⟩⟩; exact ⟨⟨hl, hall⟩, hi, his⟩
    · rintro ⟨⟨hl, hall⟩, hi, his⟩; exact ⟨⟨hl, hi⟩, ⟨hall, his⟩⟩

theorem plainInt32_iff_decode (bytes : List UInt8) (ints : List Int32) :
    PlainInt32 bytes ints ↔ Plain.decodeInt32 ints.length (Silmaril.Formats.Bytes.ofList bytes) = .ok ints := by
  unfold Plain.decodeInt32
  rw [Plain.decodeFixedWidth_ok_iff]
  simp only [Silmaril.Formats.Bytes.toList_ofList]
  constructor
  · rintro ⟨words, rfl, h⟩
    obtain ⟨hall, hmap⟩ := forall₂_iff_map.mp h
    exact ⟨by decide, words, rfl, by rw [hmap, List.length_map], hall, hmap⟩
  · rintro ⟨_, words, rfl, _, hall, hmap⟩
    exact ⟨words, rfl, forall₂_iff_map.mpr ⟨hall, hmap⟩⟩

theorem decode_length {count : Nat} {bytes : List UInt8} {ints : List Int32}
    (h : Plain.decodeInt32 count (Silmaril.Formats.Bytes.ofList bytes) = .ok ints) : ints.length = count := by
  unfold Plain.decodeInt32 at h
  obtain ⟨_, words, _, hlen, _, hmap⟩ := Plain.decodeFixedWidth_ok_iff.mp h
  rw [hmap, List.length_map, hlen]

theorem check_iff (counts : V2Counts) (levels values : List UInt8) (slots : List (Option Int32)) :
    checkRequiredV2Int32 counts levels values = some slots ↔ RequiredV2Int32 counts levels values slots := by
  unfold checkRequiredV2Int32 RequiredV2Int32
  constructor
  · intro h
    split at h
    · rename_i guards
      obtain ⟨g1, g2, g3, g4, g5⟩ := guards
      split at h
      · rename_i ints hdec
        cases h
        have hl := decode_length hdec
        refine ⟨⟨g1, g2, g3, g4⟩, g5, ints, hl, ?_, rfl⟩
        rw [plainInt32_iff_decode, hl]
        exact hdec
      · cases h
    · cases h
  · rintro ⟨⟨g1, g2, g3, g4⟩, g5, ints, hl, hp, rfl⟩
    rw [plainInt32_iff_decode, hl] at hp
    simp only [g1, g2, g3, g4, g5, and_self, ite_true, hp]

theorem sum_lengths : ∀ {ws : List (List UInt8)}, (∀ w ∈ ws, w.length = 4) →
    (ws.map List.length).sum = 4 * ws.length
  | [], _ => rfl
  | w :: ws, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [h w (List.mem_cons_self ..), sum_lengths (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    omega

theorem plainInt32_length {bytes : List UInt8} {ints : List Int32} (h : PlainInt32 bytes ints) :
    bytes.length = 4 * ints.length := by
  obtain ⟨words, rfl, hf⟩ := h
  obtain ⟨hall, hmap⟩ := forall₂_iff_map.mp hf
  rw [hmap, List.length_map, List.length_flatten, sum_lengths hall]

end Silmaril.Proofs.Formats.Parquet.FlatColumn.Expanded
