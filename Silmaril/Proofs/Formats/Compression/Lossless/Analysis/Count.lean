module

public import Silmaril.Formats.Compression.Lossless.Analysis.Count.Defs

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Count

open Silmaril.Formats.Compression.Lossless
open Silmaril.Formats.Compression.Lossless.Analysis

universe u v

theorem nodup_map_of_injective {α : Type u} {β : Type v} {f : α → β} (inj : ∀ a b, f a = f b → a = b) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_injective inj h.2⟩
    intro mem
    obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
    exact h.1 (inj b a eq ▸ hb)

theorem sum_map_const {α : Type u} (c : Nat) : ∀ l : List α, (l.map fun _ => c).sum = l.length * c
  | [] => by simp
  | _ :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_const c l]
    rw [Nat.succ_mul, Nat.add_comm]

theorem mem_allBytes (b : UInt8) : b ∈ allBytes :=
  List.mem_map.mpr ⟨b.toFin, List.mem_finRange _, UInt8.ofFin_toFin b⟩

theorem length_allBytes : allBytes.length = 256 := by
  simp [allBytes]

theorem nodup_allBytes : allBytes.Nodup := by
  apply nodup_map_of_injective _ (List.nodup_finRange 256)
  intro a b h
  have := congrArg UInt8.toFin h
  simpa using this

theorem mem_bytesOfLength : ∀ (k : Nat) (l : Bytes), l ∈ bytesOfLength k ↔ l.length = k
  | 0, l => by cases l <;> simp [bytesOfLength]
  | k + 1, l => by
    simp only [bytesOfLength, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨b, _, t, ht, rfl⟩
      simp [(mem_bytesOfLength k t).mp ht]
    · intro h
      cases l with
      | nil => simp at h
      | cons b t =>
        exact ⟨b, mem_allBytes b, t, (mem_bytesOfLength k t).mpr (by simpa using h), rfl⟩

theorem length_bytesOfLength : ∀ k : Nat, (bytesOfLength k).length = 256 ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [bytesOfLength, List.length_flatMap, List.length_map, length_bytesOfLength k]
    rw [sum_map_const, length_allBytes, Nat.pow_succ, Nat.mul_comm]

theorem nodup_flatMap_cons (L : List Bytes) (hL : L.Nodup) :
    ∀ {bs : List UInt8}, bs.Nodup → (bs.flatMap fun b => L.map (b :: ·)).Nodup
  | [], _ => by simp
  | b :: bs, h => by
    rw [List.nodup_cons] at h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nodup_map_of_injective (fun _ _ e => (List.cons.inj e).2) hL, nodup_flatMap_cons L hL h.2, ?_⟩
    intro x hx y hy same
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b', hb', hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨t', _, rfl⟩ := List.mem_map.mp hy
    exact h.1 ((List.cons.inj same).1 ▸ hb')

theorem nodup_bytesOfLength : ∀ k : Nat, (bytesOfLength k).Nodup
  | 0 => by simp [bytesOfLength]
  | k + 1 => nodup_flatMap_cons _ (nodup_bytesOfLength k) nodup_allBytes

theorem mem_bytesUpTo (m : Nat) (l : Bytes) : l ∈ bytesUpTo m ↔ l.length ≤ m := by
  simp only [bytesUpTo, List.mem_flatMap, List.mem_range, mem_bytesOfLength]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨l.length, by omega, rfl⟩

theorem length_bytesUpTo (m : Nat) : (bytesUpTo m).length = countUpTo m := by
  simp only [bytesUpTo, countUpTo, List.length_flatMap, length_bytesOfLength]

theorem countUpTo_succ (m : Nat) : countUpTo (m + 1) = countUpTo m + 256 ^ (m + 1) := by
  simp only [countUpTo]
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem countUpTo_lt : ∀ m : Nat, countUpTo m < 256 ^ (m + 1)
  | 0 => by decide
  | m + 1 => by
    rw [countUpTo_succ]
    have := countUpTo_lt m
    have p : 256 ^ (m + 1 + 1) = 256 ^ (m + 1) * 256 := Nat.pow_succ 256 (m + 1)
    omega

/-- Pigeonhole with unique witnesses: distinct elements need distinct witnesses. -/
theorem length_le_of_witness {α : Type u} {β : Type v} [DecidableEq β] {R : β → α → Prop}
    (unique : ∀ {s : β} {x y : α}, R s x → R s y → x = y) :
    ∀ {S : List α} {T : List β}, S.Nodup → (∀ x ∈ S, ∃ s ∈ T, R s x) → S.length ≤ T.length
  | [], _, _, _ => Nat.zero_le _
  | a :: S, T, nodup, cover => by
    rw [List.nodup_cons] at nodup
    obtain ⟨s, hs, ha⟩ := cover a (List.mem_cons_self ..)
    have rest : ∀ x ∈ S, ∃ t ∈ T.erase s, R t x := by
      intro x hx
      obtain ⟨t, ht, hx'⟩ := cover x (List.mem_cons_of_mem _ hx)
      refine ⟨t, List.mem_erase_of_ne ?_ |>.mpr ht, hx'⟩
      rintro rfl
      exact nodup.1 (unique ha hx' ▸ hx)
    have ih := length_le_of_witness (R := R) unique nodup.2 rest
    rw [List.length_erase_of_mem hs] at ih
    have : 0 < T.length := List.length_pos_of_mem hs
    simp only [List.length_cons]
    omega

theorem stored_ne {α : Type u} {R : Rel α} (lawful : R.Lawful) {s t : Bytes} {x y : α}
    (hx : R s x) (hy : R t y) (ne : x ≠ y) : s ≠ t := by
  rintro rfl
  exact ne (lawful hx hy)

theorem choice_injective {α : Type u} {R : Rel α} (lawful : R.Lawful) {enc : α → Bytes}
    (valid : ∀ x, R (enc x) x) {x y : α} (same : enc x = enc y) : x = y := by
  have hy := valid y
  rw [← same] at hy
  exact lawful (valid x) hy

theorem length_le_countUpTo {α : Type u} {R : Rel α} (lawful : R.Lawful) {S : List α} (nodup : S.Nodup)
    {m : Nat} (cover : ∀ x ∈ S, ∃ s, R s x ∧ s.length ≤ m) : S.length ≤ countUpTo m := by
  rw [← length_bytesUpTo]
  apply length_le_of_witness (R := R) (fun hx hy => lawful hx hy) nodup
  intro x hx
  obtain ⟨s, hs, len⟩ := cover x hx
  exact ⟨s, ⟨(mem_bytesUpTo m s).mpr len, hs⟩⟩

theorem no_universal_shortening (n : Nat) {R : Rel Bytes} (lawful : R.Lawful) :
    ¬ ∀ x : Bytes, x.length = n → ∃ s, R s x ∧ s.length < n := by
  intro shorten
  cases n with
  | zero =>
    obtain ⟨s, _, len⟩ := shorten [] rfl
    exact Nat.not_lt_zero _ len
  | succ m =>
    have bound := length_le_countUpTo (R := R) lawful (nodup_bytesOfLength (m + 1)) (m := m) (by
      intro x hx
      obtain ⟨s, hs, len⟩ := shorten x ((mem_bytesOfLength _ x).mp hx)
      exact ⟨s, hs, Nat.le_of_lt_succ len⟩)
    rw [length_bytesOfLength] at bound
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt bound (countUpTo_lt m))

end Silmaril.Proofs.Formats.Compression.Lossless.Analysis.Count
