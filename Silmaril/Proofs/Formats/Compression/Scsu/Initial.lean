module

public import Silmaril.Formats.Compression.Scsu.Initial.Defs

public section

namespace Silmaril.Proofs.Formats.Compression.Scsu.Initial

open Silmaril.Formats.Compression.Scsu.Initial

theorem squ_toNat : squ.toNat = 0x0E := rfl

theorem dynamicOffset_zero : dynamicOffset 0 = 0x80 := rfl

theorem staticOffset_zero : staticOffset 0 = 0 := rfl

theorem not_pass_of_high {n : Nat} (h : 0x80 ≤ n) : ¬ IsPass n := by
  unfold IsPass; omega

theorem not_pass_of_tag {n : Nat} (h : 0x01 ≤ n ∧ n ≤ 0x08) : ¬ IsPass n := by
  unfold IsPass; omega

theorem wire_decode {stored : List UInt8} {units : List Nat} (w : Wire stored units) :
    decodeUnits stored = some units := by
  induction w with
  | nil => rfl
  | pass h _ ih => unfold decodeUnits; simp [h, ih]
  | @window b rest units h _ ih =>
    unfold decodeUnits; simp [not_pass_of_high h, h, ih]
  | @quote t b rest units h _ ih =>
    have : ¬ 0x80 ≤ t.toNat := by omega
    unfold decodeUnits; simp [not_pass_of_tag h, this, h, ih]
  | quoteUnicode _ ih =>
    unfold decodeUnits; simp [IsPass, squ, ih]

theorem decode_wire : ∀ (n : Nat) (stored : List UInt8) (units : List Nat), stored.length ≤ n →
    decodeUnits stored = some units → Wire stored units
  | _, [], units, _, h => by
    simp [decodeUnits] at h
    subst h
    exact .nil
  | n + 1, b :: rest, units, len, h => by
    simp only [List.length_cons] at len
    unfold decodeUnits at h
    split at h
    · rename_i hp
      obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .pass hp (decode_wire n rest us (by omega) hus)
    · split at h
      · rename_i _ hh
        obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .window hh (decode_wire n rest us (by omega) hus)
      · split at h
        · rename_i _ _ ht
          split at h
          · rename_i q rest'
            obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.mp h
            simp only [List.length_cons] at len
            exact .quote ht (decode_wire n rest' us (by omega) hus)
          · cases h
        · split at h
          · rename_i _ _ _ hs
            subst hs
            split at h
            · rename_i hb lb rest'
              obtain ⟨us, hus, rfl⟩ := Option.map_eq_some_iff.mp h
              simp only [List.length_cons] at len
              exact .quoteUnicode (decode_wire n rest' us (by omega) hus)
            · cases h
          · cases h

theorem wire_iff (stored : List UInt8) (units : List Nat) : Wire stored units ↔ decodeUnits stored = some units :=
  ⟨wire_decode, decode_wire stored.length stored units (Nat.le_refl _)⟩

theorem wire_functional {stored : List UInt8} {us vs : List Nat} (h : Wire stored us) (h' : Wire stored vs) :
    us = vs := by
  rw [wire_iff] at h h'
  rw [h] at h'
  exact Option.some.inj h'

theorem char_valid (c : Char) : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := by
  have h := c.valid
  unfold UInt32.isValidChar Nat.isValidChar at h
  exact h

theorem charUnits_append_inj {c d : Char} {U V : List Nat} (h : charUnits c ++ U = charUnits d ++ V) :
    c = d ∧ U = V := by
  have vc := char_valid c
  have vd := char_valid d
  unfold charUnits at h
  split at h <;> split at h
  · simp only [List.singleton_append, List.cons.injEq] at h
    exact ⟨Char.toNat_inj.mp h.1, h.2⟩
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    omega
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    omega
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨Char.toNat_inj.mp (by omega), h3⟩

theorem charUnits_ne_nil (c : Char) : charUnits c ≠ [] := by
  unfold charUnits; split <;> simp

theorem flatMap_charUnits_inj : ∀ {l m : List Char}, l.flatMap charUnits = m.flatMap charUnits → l = m
  | [], [], _ => rfl
  | [], d :: m, h => by
    simp only [List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h.symm).1 (charUnits_ne_nil d)
  | c :: l, [], h => by
    simp only [List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 (charUnits_ne_nil c)
  | c :: l, d :: m, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨rfl, rest⟩ := charUnits_append_inj h
    rw [flatMap_charUnits_inj rest]

theorem utf16_inj {s t : String} (h : utf16 s = utf16 t) : s = t :=
  String.toList_inj.mp (flatMap_charUnits_inj h)

theorem decodes_unique {stored : List UInt8} {s t : String} (hs : Decodes stored s) (ht : Decodes stored t) :
    s = t :=
  utf16_inj (wire_functional hs ht)

theorem charUnits_lt {c : Char} : ∀ u ∈ charUnits c, u < 0x10000 := by
  have vc := char_valid c
  unfold charUnits
  split
  · intro u hu; simp at hu; omega
  · intro u hu
    simp at hu
    have : (c.toNat - 0x10000) / 0x400 < 0x400 := by omega
    have : (c.toNat - 0x10000) % 0x400 < 0x400 := Nat.mod_lt _ (by decide)
    omega

theorem wire_encodeUnit {u : Nat} (lt : u < 0x10000) {rest : List UInt8} {units : List Nat}
    (w : Wire rest units) : Wire (encodeUnit u ++ rest) (u :: units) := by
  unfold encodeUnit
  split
  · rename_i h
    have hlt : u < 256 := by unfold IsPass at h; omega
    have e : (UInt8.ofNat u).toNat = u := by rw [UInt8.toNat_ofNat']; omega
    rcases h with hp | hh
    · have := Wire.pass (b := UInt8.ofNat u) (by rw [e]; exact hp) w
      rw [e] at this
      exact this
    · have := Wire.window (b := UInt8.ofNat u) (by rw [e]; exact hh.1) w
      rw [e, dynamicOffset_zero] at this
      have k : 0x80 + (u - 0x80) = u := by omega
      rw [k] at this
      exact this
  · split
    · rename_i _ hlt
      have e : (UInt8.ofNat u).toNat = u := by rw [UInt8.toNat_ofNat']; omega
      have := Wire.quote (t := 0x01) (b := UInt8.ofNat u) (by decide) w
      have k : quoted ((0x01 : UInt8).toNat - 1) (UInt8.ofNat u).toNat = u := by
        rw [e]; simp [quoted, hlt, staticOffset]
      rw [k] at this
      exact this
    · have := Wire.quoteUnicode (hb := UInt8.ofNat (u / 0x100)) (lb := UInt8.ofNat (u % 0x100)) w
      have k : (UInt8.ofNat (u / 0x100)).toNat * 0x100 + (UInt8.ofNat (u % 0x100)).toNat = u := by
        rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']; omega
      rw [k] at this
      exact this

theorem wire_flatMap : ∀ (us : List Nat), (∀ u ∈ us, u < 0x10000) → Wire (us.flatMap encodeUnit) us
  | [], _ => .nil
  | u :: us, h => by
    rw [List.flatMap_cons]
    exact wire_encodeUnit (h u (List.mem_cons_self ..))
      (wire_flatMap us (fun v hv => h v (List.mem_cons_of_mem _ hv)))

theorem decodes_encode (s : String) : Decodes (encode s) s := by
  apply wire_flatMap
  intro u hu
  obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hu
  exact charUnits_lt u hc

end Silmaril.Proofs.Formats.Compression.Scsu.Initial
